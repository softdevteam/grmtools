use crate::{
    Span, Spanned,
    yacc::{
        YaccGrammarError, YaccGrammarErrorKind, YaccKind, YaccOriginalActionKind, parser::SpansKind,
    },
};
use regex::{Regex, RegexBuilder};
use std::{
    collections::hash_map::Entry,
    collections::{HashMap, HashSet},
    error::Error,
    fmt,
    sync::LazyLock,
};

/// An error regarding the `%grmtools` header section.
///
/// It could be any of:
///
/// * An error during parsing the section.
/// * An error resulting from a value in the section having an invalid value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeaderError {
    pub kind: HeaderErrorKind,
    pub locations: Vec<Span>,
}

impl Error for HeaderError {}
impl fmt::Display for HeaderError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.kind)
    }
}

impl From<HeaderError> for YaccGrammarError {
    fn from(e: HeaderError) -> YaccGrammarError {
        YaccGrammarError {
            kind: YaccGrammarErrorKind::Header(e.clone().kind, e.spanskind()),
            spans: e.locations,
        }
    }
}

impl Spanned for HeaderError {
    fn spans(&self) -> &[Span] {
        self.locations.as_slice()
    }

    fn spanskind(&self) -> SpansKind {
        match self.kind {
            HeaderErrorKind::DuplicateEntry => SpansKind::DuplicationError,
            _ => SpansKind::Error,
        }
    }
}

// This is essentially a tuple that needs a newtype so we can implement `From` for it.
// Thus we aren't worried about it being `pub`.
#[derive(Debug, PartialEq, Clone)]
#[doc(hidden)]
pub struct HeaderValue(pub Span, pub Value);

#[derive(Debug, Eq, PartialEq, Clone)]
#[non_exhaustive]
pub enum HeaderErrorKind {
    MissingGrmtoolsSection,
    IllegalName,
    ExpectedToken(char),
    UnexpectedToken(char, &'static str),
    /// An entry occurs multiple times in the header having a span for each entry.
    /// Requires two or more spans.
    DuplicateEntry,
    /// Very similar to DuplicateEntry except that requires two spans.
    /// When a value is specified in the builder and a header there is only one span.
    ConflictingEntry(&'static str),
    /// The value for the corresponding key was invalid.
    InvalidEntry(&'static str),
    /// The key itself was invalid for the given reason.
    InvalidKey {
        key: String,
        reason: &'static str,
    },
    ConversionError(&'static str, String),
}

impl fmt::Display for HeaderErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let s = match self {
            HeaderErrorKind::MissingGrmtoolsSection => "Missing %grmtools section",
            HeaderErrorKind::IllegalName => "Illegal name",
            HeaderErrorKind::ExpectedToken(c) => &format!("Expected token: '{}'", c),
            HeaderErrorKind::UnexpectedToken(c, hint) => {
                &format!("Unxpected token: '{}', {} ", c, hint)
            }
            HeaderErrorKind::InvalidEntry(s) => &format!("Invalid entry: '{}'", s),
            HeaderErrorKind::InvalidKey { key, reason } => {
                &format!("Invalid key '{key}': {reason}")
            }
            HeaderErrorKind::DuplicateEntry => "Duplicate Entry",
            HeaderErrorKind::ConflictingEntry(s) => &format!("Conflicting Entry: '{}'", s),
            HeaderErrorKind::ConversionError(t, err_str) => {
                &format!("Converting header value to type '{}': {}", t, err_str)
            }
        };
        write!(f, "{}", s)
    }
}

/// Parser for the `%grmtools` section
#[doc(hidden)]
pub struct GrmtoolsSectionParser<'input> {
    src: &'input str,
    required: bool,
    crate_hint: CrateHint,
}

/// Specifies which crate the header being parsed belongs to.
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub enum CrateHint {
    LRPar,
    LRLex,
}

/// The value contained within a `Header`
///
/// To be useful across diverse crates this types fields are largely limited to types derived from `core::` types.
/// like booleans, numeric types, and string values. The exception to this is `Namespaced` which still must
///  be able to be marshalled through a string value.
///
/// The generic parameter `T` indicates the source of the value, for values read from a `%grmtools` section
/// this should be a `Span`. For other values which stem from command line arguments, or a programmatic interface
/// this should be a `Location`.
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum Value {
    String(String, Span),
    Num(u64, Span),
    Bool(bool, Span),
    Array(Vec<Value>, Span),
    /// A Rust like value, with an optional type namespace.
    /// For instance, you can omit the optional prefix `YaccKind::`
    /// specifying `YaccKind::Grmtools` or `Grmtools`.
    ///
    /// Further examples of `Namespaced` values:
    /// * YaccKind::Original(UserAction) or YaccKind::Original(YaccOriginalActionKind::UserAction)
    /// * Original(UserAction) or Original(YaccOriginalActionKind::UserAction)
    Namespaced(String, Span),
}

impl TryFrom<&HeaderValue> for bool {
    type Error = HeaderError;
    fn try_from(val: &HeaderValue) -> Result<bool, Self::Error> {
        (&val.1).try_into()
    }
}

impl TryFrom<&Value> for bool {
    type Error = HeaderError;

    fn try_from(val: &Value) -> Result<Self, Self::Error> {
        macro_rules! fmt_err {
            ($found:literal, $span:ident) => {
                Err(HeaderError {
                    kind: HeaderErrorKind::ConversionError("bool", $found.to_string()),
                    locations: vec![*$span],
                })
            };
        }

        match val {
            Value::Bool(flag, _) => Ok(*flag),
            Value::String(_, span) => fmt_err!("Found string", span),
            Value::Num(_, span) => fmt_err!("Found numeric", span),
            Value::Array(_, span) => fmt_err!("Found array", span),
            Value::Namespaced(_, span) => fmt_err!("Found namespaced value", span),
        }
    }
}

macro_rules! try_into_numeric {
    ($typ:ty) => {
        impl TryInto<$typ> for &HeaderValue {
            type Error = HeaderError;
            #[allow(unreachable_code)]
            fn try_into(self) -> Result<$typ, Self::Error> {
                macro_rules! fmt_err {
                    ($found:literal,$span:ident) => {
                        Err(HeaderError {
                            kind: HeaderErrorKind::ConversionError(
                                stringify!($typ),
                                $found.to_string(),
                            ),
                            locations: vec![$span],
                        })
                    };
                }
                match self.1 {
                    Value::Num(num, span) => <$typ>::try_from(num).map_err(|e| HeaderError {
                        kind: HeaderErrorKind::ConversionError(stringify!($typ), e.to_string()),
                        locations: vec![span],
                    }),
                    Value::Bool(_, span) => fmt_err!("Found bool", span),
                    Value::String(_, span) => fmt_err!("Found string", span),
                    Value::Array(_, span) => fmt_err!("Found array", span),
                    Value::Namespaced(_, span) => fmt_err!("Found namespaced value", span),
                }
            }
        }
    };
}

try_into_numeric!(u64);
try_into_numeric!(usize);
try_into_numeric!(u32);
try_into_numeric!(u16);
try_into_numeric!(u8);

static RE_LEADING_WS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^[\p{Pattern_White_Space}]*").unwrap());

static RE_NAME: LazyLock<Regex> = LazyLock::new(|| {
    RegexBuilder::new(r"^[A-Z][A-Z_\.]*")
        .case_insensitive(true)
        .build()
        .unwrap()
});

#[doc(hidden)]
pub static RE_CRATE_DOT: LazyLock<Regex> = LazyLock::new(|| {
    RegexBuilder::new(r"^[A-Z][A-Z_]*\.")
        .case_insensitive(true)
        .build()
        .unwrap()
});

static RE_DIGITS: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^[0-9]+").unwrap());

static RE_STRING: LazyLock<Regex> = LazyLock::new(|| Regex::new(r#"^\"(\\.|[^"\\])*\""#).unwrap());

#[doc(hidden)]
pub static LRPAR_PREFIX_MAP: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut map: HashMap<&str, &str> = HashMap::new();
    let cfgrammar = ["yacckind"];
    let lrpar = [
        "recoverer",
        "test_files",
        "serialisation_format",
        "show_warnings",
        "warnings_are_errors",
    ];

    for s in cfgrammar {
        map.insert(s, "cfgrammar");
    }
    for s in lrpar {
        map.insert(s, "lrpar");
    }
    map
});

#[doc(hidden)]
pub static LRLEX_PREFIX_MAP: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut map: HashMap<&str, &str> = HashMap::new();
    let lrlex = [
        "lexerkind",
        "allow_wholeline_comments",
        "posix_escapes",
        "ignore_verbatim_code",
        "show_warnings",
        "warnings_are_errors",
    ];
    let regex = [
        "case_insensitive",
        "dot_matches_new_line",
        "multi_line",
        "octal",
        "swap_greed",
        "ignore_whitespace",
        "unicode",
        "size_limit",
        "dfa_size_limit",
        "nest_limit",
    ];
    for s in lrlex {
        map.insert(s, "lrlex");
    }
    for s in regex {
        map.insert(s, "regex");
    }
    map
});

#[doc(hidden)]
pub static CFGRAMMAR_KEYS: LazyLock<HashSet<&'static str>> =
    LazyLock::new(|| HashSet::from_iter(["cfgrammar.yacckind"]));

#[doc(hidden)]
pub static LRPAR_KEYS: LazyLock<HashSet<&'static str>> = LazyLock::new(|| {
    HashSet::from_iter([
        "lrpar.recoverer",
        "lrpar.test_files",
        "lrpar.serialisation_format",
        "lrpar.show_warnings",
        "lrpar.warnings_are_errors",
    ])
});

#[doc(hidden)]
pub static LRLEX_KEYS: LazyLock<HashSet<&'static str>> = LazyLock::new(|| {
    HashSet::from_iter([
        "lrlex.lexerkind",
        "lrlex.allow_wholeline_comments",
        "lrlex.posix_escapes",
        "lrlex.ignore_verbatim_code",
        "lrlex.show_warnings",
        "lrlex.warnings_are_errors",
    ])
});

#[doc(hidden)]
pub static REGEX_KEYS: LazyLock<HashSet<&'static str>> = LazyLock::new(|| {
    HashSet::from_iter([
        "regex.case_insensitive",
        "regex.dot_matches_new_line",
        "regex.multi_line",
        "regex.octal",
        "regex.swap_greed",
        "regex.ignore_whitespace",
        "regex.unicode",
        "regex.size_limit",
        "regex.dfa_size_limit",
        "regex.nest_limit",
    ])
});

const MAGIC: &str = "%grmtools";

fn add_duplicate_occurrence(
    errs: &mut Vec<HeaderError>,
    kind: HeaderErrorKind,
    orig_span: Span,
    dup_span: Span,
) {
    if !errs.iter_mut().any(|e| {
        if e.kind == kind && e.locations[0] == orig_span {
            e.locations.push(dup_span);
            true
        } else {
            false
        }
    }) {
        errs.push(HeaderError {
            kind,
            locations: vec![orig_span, dup_span],
        });
    }
}

impl<'input> GrmtoolsSectionParser<'input> {
    fn parse_value(&'_ self, mut i: usize) -> Result<(Value, usize), HeaderError> {
        i = self.parse_ws(i);
        match RE_DIGITS.find(&self.src[i..]) {
            Some(m) => {
                let num_span = Span::new(i + m.start(), i + m.end());
                let num_str = &self.src[num_span.start()..num_span.end()];
                // If the above regex matches we expect this to succeed.
                let num = str::parse::<u64>(num_str).unwrap();
                let val = Value::Num(num, num_span);
                i = self.parse_ws(num_span.end());
                Ok((val, i))
            }
            None => match RE_STRING.find(&self.src[i..]) {
                Some(m) => {
                    let end = i + m.end();
                    // Trim the leading and trailing quotes.
                    let str_span = Span::new(i + m.start() + 1, end - 1);
                    let str = &self.src[str_span.start()..str_span.end()];
                    let setting = Value::String(str.to_string(), str_span);
                    // After the trailing quotes.
                    i = self.parse_ws(end);
                    Ok((setting, i))
                }
                None => {
                    if let Some(mut j) = self.lookahead_is("[", i) {
                        let mut vals = Vec::new();
                        loop {
                            j = self.parse_ws(j);
                            if let Some(end_pos) = self.lookahead_is("]", j) {
                                return Ok((Value::Array(vals, Span::new(i, end_pos)), end_pos));
                            }
                            if let Ok((val, k)) = self.parse_value(j) {
                                vals.push(val);
                                j = self.parse_ws(k);
                            }
                            if let Some(k) = self.lookahead_is(",", j) {
                                j = k
                            }
                        }
                    } else {
                        let ((path_val, path_span), j) = self.parse_namespaced(i)?;
                        i = self.parse_ws(j);
                        if let Some(j) = self.lookahead_is("(", i) {
                            let ((arg, _), j) = self.parse_namespaced(j)?;
                            i = self.parse_ws(j);
                            if let Some(j) = self.lookahead_is(")", i) {
                                i = self.parse_ws(j);
                                let span = Span::new(path_span.start(), j);
                                Ok(((Value::Namespaced(format!("{path_val}({arg})"), span)), i))
                            } else {
                                Err(HeaderError {
                                    kind: HeaderErrorKind::ExpectedToken(')'),
                                    locations: vec![Span::new(i, i)],
                                })
                            }
                        } else {
                            Ok((Value::Namespaced(path_val, path_span), i))
                        }
                    }
                }
            },
        }
    }

    pub fn parse_key_value(
        &'_ self,
        mut i: usize,
    ) -> Result<(String, Span, Value, usize), HeaderError> {
        if let Some(j) = self.lookahead_is("!", i) {
            let (flag_name, k) = self.parse_name(j)?;
            Ok((
                flag_name,
                Span::new(j, k),
                Value::Bool(false, Span::new(i, k)),
                self.parse_ws(k),
            ))
        } else {
            let (key_name, j) = self.parse_name(i)?;
            let key_span = Span::new(i, j);
            i = self.parse_ws(j);
            if let Some(j) = self.lookahead_is(":", i) {
                let (val, j) = self.parse_value(j)?;
                Ok((key_name, key_span, val, j))
            } else {
                Ok((key_name, key_span, Value::Bool(true, key_span), i))
            }
        }
    }

    fn parse_namespaced(&self, mut i: usize) -> Result<((String, Span), usize), HeaderError> {
        // Either a name alone, or a type::name.
        let (name, j) = self.parse_name(i)?;
        let name_span = Span::new(i, j);
        i = self.parse_ws(j);
        if let Some(j) = self.lookahead_is("::", i) {
            i = self.parse_ws(j);
            let (member_val, j) = self.parse_name(i)?;
            let member_val_span = Span::new(i, j);
            i = self.parse_ws(j);
            let span = Span::new(name_span.start(), member_val_span.end());
            Ok(((format!("{name}::{member_val}"), span), i))
        } else {
            Ok(((name, name_span), i))
        }
    }

    /// Parses any `%grmtools` section at the beginning of `src`.
    /// If `required` is true, the parse function will
    /// return an error if the `%grmtools` section is
    /// missing.
    ///
    /// If required is set and the section is empty, no error will be
    /// produced. If a caller requires a value they should
    /// produce an error that specifies the required value.
    ///
    pub fn new(src: &'input str, required: bool, crate_hint: CrateHint) -> Self {
        Self {
            src,
            required,
            crate_hint,
        }
    }

    #[allow(clippy::type_complexity)]
    pub fn parse(&'_ self) -> Result<(Header, usize), Vec<HeaderError>> {
        let mut errs = Vec::new();
        if let Some(mut i) = self.lookahead_is(MAGIC, self.parse_ws(0)) {
            let mut ret = Header::new();
            i = self.parse_ws(i);
            let section_start_pos = i;
            if let Some(j) = self.lookahead_is("{", i) {
                i = self.parse_ws(j);
                while self.lookahead_is("}", i).is_none() && i < self.src.len() {
                    let (key, key_loc, val, j) = match self.parse_key_value(i) {
                        Ok((key, key_loc, val, pos)) => {
                            let key = if !RE_CRATE_DOT.is_match(&key) {
                                let inferred_prefix = match self.crate_hint {
                                    CrateHint::LRLex => LRLEX_PREFIX_MAP.get(key.as_str()),
                                    CrateHint::LRPar => LRPAR_PREFIX_MAP.get(key.as_str()),
                                };
                                if let Some(crate_name) = inferred_prefix {
                                    format!("{crate_name}.{key}")
                                } else {
                                    errs.push(HeaderError {
                                        kind: HeaderErrorKind::IllegalName,
                                        locations: vec![key_loc],
                                    });
                                    return Err(errs);
                                }
                            } else {
                                key
                            };
                            (key, key_loc, val, pos)
                        }
                        Err(e) => {
                            errs.push(e);
                            return Err(errs);
                        }
                    };
                    match ret.entry(key) {
                        Entry::Occupied(orig) => {
                            let HeaderValue(orig_loc, _): &HeaderValue = orig.get();
                            add_duplicate_occurrence(
                                &mut errs,
                                HeaderErrorKind::DuplicateEntry,
                                *orig_loc,
                                key_loc,
                            )
                        }
                        Entry::Vacant(entry) => {
                            entry.insert(HeaderValue(key_loc, val));
                        }
                    }
                    if let Some(j) = self.lookahead_is(",", j) {
                        i = self.parse_ws(j);
                        continue;
                    } else {
                        i = self.parse_ws(j);
                        break;
                    }
                }
                if let Some(j) = self.lookahead_is("*", i) {
                    errs.push(HeaderError {
                        kind: HeaderErrorKind::UnexpectedToken(
                            '*',
                            "perhaps this is a glob, in which case it requires string quoting.",
                        ),
                        locations: vec![Span::new(i, j)],
                    });
                    Err(errs)
                } else if let Some(i) = self.lookahead_is("}", i) {
                    if errs.is_empty() {
                        Ok((ret, i))
                    } else {
                        Err(errs)
                    }
                } else {
                    errs.push(HeaderError {
                        kind: HeaderErrorKind::ExpectedToken('}'),
                        locations: vec![Span::new(section_start_pos, i)],
                    });
                    Err(errs)
                }
            } else {
                errs.push(HeaderError {
                    kind: HeaderErrorKind::ExpectedToken('{'),
                    locations: vec![Span::new(i, i)],
                });
                Err(errs)
            }
        } else if self.required {
            errs.push(HeaderError {
                kind: HeaderErrorKind::MissingGrmtoolsSection,
                locations: vec![Span::new(0, 0)],
            });
            Err(errs)
        } else {
            Ok((Header::new(), 0))
        }
    }

    fn parse_name(&self, i: usize) -> Result<(String, usize), HeaderError> {
        match RE_NAME.find(&self.src[i..]) {
            Some(m) => {
                assert_eq!(m.start(), 0);
                Ok((self.src[i..i + m.end()].to_string(), i + m.end()))
            }
            None => {
                if self.src[i..].starts_with("*") {
                    Err(HeaderError {
                        kind: HeaderErrorKind::UnexpectedToken(
                            '*',
                            "perhaps this is a glob, in which case it requires string quoting.",
                        ),
                        locations: vec![Span::new(i, i)],
                    })
                } else {
                    Err(HeaderError {
                        kind: HeaderErrorKind::IllegalName,
                        locations: vec![Span::new(i, i)],
                    })
                }
            }
        }
    }

    fn lookahead_is(&self, s: &'static str, i: usize) -> Option<usize> {
        if self.src[i..].starts_with(s) {
            Some(i + s.len())
        } else {
            None
        }
    }

    fn parse_ws(&self, i: usize) -> usize {
        RE_LEADING_WS
            .find(&self.src[i..])
            .map(|m| m.end() + i)
            .unwrap_or(i)
    }
}

/// A data structure representation of the %grmtools section.
#[doc(hidden)]
pub type Header = HashMap<String, HeaderValue>;

impl TryFrom<&Value> for YaccKind {
    type Error = HeaderError;
    fn try_from(value: &Value) -> Result<YaccKind, HeaderError> {
        match value {
            Value::Namespaced(kind, loc) => match kind.as_str() {
                "YaccKind::Grmtools" | "Grmtools" => Ok(YaccKind::Grmtools),
                "YaccKind::Eco" | "Eco" => Ok(YaccKind::Eco),
                "YaccKind::Original(UserAction)"
                | "Original(UserAction)"
                | "Original(YaccOriginalActionKind::UserAction)"
                | "YaccKind::Original(YaccOriginalActionKind::UserAction)" => {
                    Ok(YaccKind::Original(YaccOriginalActionKind::UserAction))
                }
                "YaccKind::Original(NoAction)"
                | "Original(NoAction)"
                | "Original(YaccOriginalActionKind::NoAction)"
                | "YaccKind::Original(YaccOriginalActionKind::NoAction)" => {
                    Ok(YaccKind::Original(YaccOriginalActionKind::NoAction))
                }
                "YaccKind::Original(GenericParseTree)"
                | "Original(GenericParseTree)"
                | "Original(YaccOriginalActionKind::GenericParseTree)"
                | "YaccKind::Original(YaccOriginalActionKind::GenericParseTree)" => {
                    Ok(YaccKind::Original(YaccOriginalActionKind::GenericParseTree))
                }
                _ => Err(HeaderError {
                    kind: HeaderErrorKind::InvalidEntry("cfgrammar.yacckind"),
                    locations: vec![*loc],
                }),
            },
            val => Err(HeaderError {
                kind: HeaderErrorKind::InvalidEntry("cfgrammar.yacckind"),
                locations: vec![val.primary_span()],
            }),
        }
    }
}

impl Value {
    #[doc(hidden)]
    pub fn primary_span(&self) -> Span {
        match self {
            Self::Array(_, span)
            | Self::Bool(_, span)
            | Self::Num(_, span)
            | Self::Namespaced(_, span)
            | Self::String(_, span) => *span,
        }
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn test_header_missing_curly_bracket() {
        let srcs = [
            "%grmtools { a",
            "%grmtools { a, b",
            "%grmtools { a, b,",
            "%grmtools { yacckind",
            "%grmtools { yacckind:",
            "%grmtools { yacckind: GrmTools",
            "%grmtools { yacckind: GrmTools,",
            r#"%grmtools { test_files: ""#,
            r#"%grmtools { test_files: "test"#,
            r#"%grmtools { test_files: "test""#,
            r#"%grmtools { test_files: "test","#,
            "%grmtools { !flag",
            "%grmtools { !flag,",
        ];
        for src in srcs {
            for flag in [true, false] {
                let parser = GrmtoolsSectionParser::new(src, flag, CrateHint::LRPar);
                let res = parser.parse();
                assert!(res.is_err());
            }
        }
    }

    #[test]
    fn test_header_missing_curly_bracket_empty() {
        let src = "%grmtools {";
        for flag in [true, false] {
            let parser = GrmtoolsSectionParser::new(src, flag, CrateHint::LRPar);
            let res = parser.parse();
            assert!(res.is_err());
        }
    }

    #[test]
    fn test_header_missing_curly_bracket_invalid() {
        let src = "%grmtools {####";
        for flag in [true, false] {
            let parser = GrmtoolsSectionParser::new(src, flag, CrateHint::LRPar);
            let res = parser.parse();
            assert!(res.is_err());
        }
    }

    #[test]
    fn test_header_duplicates() {
        let src = "%grmtools {test.dupe, !test.dupe, test.dupe: test}";
        for flag in [true, false] {
            let parser = GrmtoolsSectionParser::new(src, flag, CrateHint::LRPar);
            let res = parser.parse();
            let errs = res.unwrap_err();
            assert_eq!(errs.len(), 1);
            assert_eq!(errs[0].kind, HeaderErrorKind::DuplicateEntry);
            assert_eq!(errs[0].locations.len(), 3);
        }
    }

    #[test]
    fn test_unquoted_globs() {
        let srcs = [
            "%grmtools {test_files: *.test,}",
            "%grmtools {test_files: foo*.test,}",
        ];
        for src in srcs {
            let parser = GrmtoolsSectionParser::new(src, true, CrateHint::LRPar);
            let res = parser.parse();
            let errs = res.unwrap_err();
            assert_eq!(errs.len(), 1);
            match errs[0] {
                HeaderError {
                    kind: HeaderErrorKind::UnexpectedToken('*', _),
                    locations: _,
                } => (),
                _ => panic!("Expected glob specific error"),
            }
        }
    }
}
