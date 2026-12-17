//! A *Sans-I/O* builder for lexer code generation.
//!
//! **Note:** [CTLexerBuilder](crate::CTLexerBuilder) presents a simpler interface when generating code from cargo.
//!
//! The code generation process has three phases, represented by the following types (in order):
//!
//! 1. [LexerSrcEnv] Owns and collects arguments needed to generate a [LexerDef] from a grammar source string.
//! 2. [LexerBuildEnv] Owns a [LexerDef] generated from the previous phase and collects arguments needed for code generation.
//! 3. [LexerCodegen] From the lexer def, and rule id mappings generates a rust source [String].
//!
//! In addition to generating code this module will parse entries in the `%grmtools` header affecting
//! code generation, and provide convenience methods for accessing other entries also configurable
//! via builder methods.

use cfgrammar::header::{
    CrateHint, GrmtoolsSectionParser, Header, HeaderError, HeaderErrorKind, HeaderValue,
    LRLEX_KEYS, REGEX_KEYS,
};
use lrpar::LexerTypes;

use crate::{
    DEFAULT_LEX_FLAGS, LRNonStreamingLexerDef, LexBuildError, LexCompatibility, LexFlags, LexerDef,
    LexerKind, POSIX_LEX_FLAGS, UNSPECIFIED_LEX_FLAGS, Visibility,
};
use proc_macro2::{Ident, TokenStream};
use quote::{ToTokens, TokenStreamExt, format_ident, quote};
use regex::Regex;
use std::{
    any::type_name,
    collections::HashMap,
    fmt::{self, Write as _},
    marker::PhantomData,
    path::Path,
    sync::LazyLock,
};

static RE_TOKEN_ID: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^[a-zA-Z_][a-zA-Z_0-9]*$").unwrap());

/// Errors produced by a lexer source environment.
#[non_exhaustive]
pub enum LexerSrcEnvError {
    HeaderError(HeaderError),
    MissingModName,
    LexBuildError(LexBuildError),
}

impl From<HeaderError> for LexerSrcEnvError {
    fn from(it: HeaderError) -> Self {
        LexerSrcEnvError::HeaderError(it)
    }
}

impl fmt::Display for LexerSrcEnvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&match self {
            Self::HeaderError(e) => e.to_string(),
            Self::MissingModName => "Code generator requires a mod name".to_string(),
            Self::LexBuildError(e) => e.to_string(),
        })
    }
}

/// The first step of the code generation process.
///
/// A lexer source environment owns a lexer source string, the contents of a *.l* file.
/// It collects the arguments needed to generate an [LexerDef], and can construct a [LexerBuildEnv].
pub struct LexerSrcEnv<'a, LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    src: &'a str,
    fallback_modname: Option<String>,
    phantom_storaget: PhantomData<LexerTypesT::StorageT>,
}

/// Arguments that may be specified when construcing a [LexerBuildEnv]
pub struct LexerBuildEnvArgs {
    compat_mode: Option<LexCompatibility>,
    mod_name: Option<String>,
    lexerkind: Option<LexerKind>,
    lex_flags: LexFlags,
    visibility: Visibility,
    warnings_are_errors: Option<bool>,
    warnings_are_errors_default: bool,
    show_warnings: Option<bool>,
    show_warnings_default: bool,
}

impl LexerBuildEnvArgs {
    /// Constructs a new argument builder for the build environment.
    pub fn new() -> Self {
        Self {
            compat_mode: None,
            mod_name: None,
            lexerkind: None,
            lex_flags: UNSPECIFIED_LEX_FLAGS,
            visibility: Visibility::Private,
            warnings_are_errors: None,
            warnings_are_errors_default: true,
            show_warnings: None,
            show_warnings_default: true,
        }
    }

    /// Sets the mod name.
    pub fn mod_name(mut self, mod_name: Option<String>) -> Self {
        self.mod_name = mod_name;
        self
    }

    /// Sets the lexerkind.
    pub fn lexerkind(mut self, lexerkind: Option<LexerKind>) -> Self {
        self.lexerkind = lexerkind;
        self
    }

    /// Sets the visibility.
    pub fn visibility(mut self, visibility: Visibility) -> Self {
        self.visibility = visibility;
        self
    }

    /// Sets the lex flags.
    pub fn lex_flags(mut self, lex_flags: LexFlags) -> Self {
        self.lex_flags = lex_flags;
        self
    }

    /// Sets the compatibility mode.
    pub fn compatible_with(mut self, mode: Option<LexCompatibility>) -> Self {
        self.compat_mode = mode;
        self
    }
}

/// The second step of the code generation process.
///
/// Owns a [LexerDef] generated from a [LexerSrcEnv] and collects arguments relevant to code generation.
pub struct LexerBuildEnv<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    mod_name: String,
    lexerkind: LexerKind,
    visibility: Visibility,
    lexerdef: LRNonStreamingLexerDef<LexerTypesT>,
    /// The value `warnings_are_errors` is resolved to the first available value searched in the following order:
    ///
    /// 1. The value of the [LexerBuildEnvArgs] field if it is `Some`.
    /// 2. A value `warnings_are_errors` contained in a `%grmtools` header if it is present.
    /// 3. The value of the [LexerBuildEnvArgs] field `warnings_are_errors_default` or true.
    warnings_are_errors: bool,
    /// The value `show_warnings` is resolved to the first available value searched in the following order:
    ///
    /// 1. The value of the [LexerBuildEnvArgs] field if it is `Some`.
    /// 2. A value `show_warnings` contained in a `%grmtools` header if it is present.
    /// 3. The value of the [LexerBuildEnvArgs] field `show_warnings_default` or true.
    show_warnings: bool,
}

/// Artifacts built during the [LexerBuildEnv] phase.
#[non_exhaustive]
pub struct LexerBuildEnvBundle<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    pub lexerdef: LRNonStreamingLexerDef<LexerTypesT>,
}

/// The final step of the code generation process.
///
/// The mechanism to generate rust source code [String] representation of a lexer.
pub struct LexerCodegen<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    rule_ids_map: Option<HashMap<String, LexerTypesT::StorageT>>,
    timestamp: String,
}

/// Artifacts built during the [LexerCodegen] phase.
#[non_exhaustive]
pub struct LexerCodegenBundle<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    _phantom_token: PhantomData<LexerTypesT>,
}

impl<'a, LexerTypesT> LexerSrcEnv<'a, LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    /// Constructs a new [LexerSrcEnv] given a [String] containing the contents of a `.y` file
    /// and an optional path to the grammar.
    ///
    /// The path is only used as information, there will not be any filesystem interactions
    /// involving the path.
    pub fn new(
        src: &'a str,
        path: Option<&Path>,
        _: crate::unstable_api::UnstableApi,
    ) -> LexerSrcEnv<'a, LexerTypesT> {
        let fallback_modname = if let Some(lexerp) = path {
            // The user hasn't specified a module name, so we create one automatically: what we
            // do is strip off all the filename extensions (note that it's likely that inp ends
            // with `l.rs`, so we potentially have to strip off more than one extension) and
            // then add `_l` to the end.
            let mut stem = lexerp.to_str().unwrap();
            loop {
                let new_stem = Path::new(stem).file_stem().unwrap().to_str().unwrap();
                if stem == new_stem {
                    break;
                }
                stem = new_stem;
            }
            Some(format!("{}_l", stem))
        } else {
            None
        };
        LexerSrcEnv {
            src,
            fallback_modname,
            phantom_storaget: PhantomData,
        }
    }

    /// Looks up the `mod_name` from the `args`, and defaults to
    /// the `{filename}_l` with any file extenstion stripped off.
    fn resolve_mod_name(&self, args: &LexerBuildEnvArgs) -> Result<String, LexerSrcEnvError> {
        match &args.mod_name {
            Some(s) => Ok(s.to_owned()),
            None => self
                .fallback_modname
                .as_ref()
                .ok_or(LexerSrcEnvError::MissingModName)
                .map(|s| s.to_string()),
        }
    }

    fn parse_header(&self) -> Result<(Header, usize), Vec<LexerSrcEnvError>> {
        GrmtoolsSectionParser::new(self.src, false, CrateHint::LRLex)
            .parse()
            .map_err(|es| {
                es.into_iter()
                    .map(LexerSrcEnvError::HeaderError)
                    .collect::<Vec<_>>()
            })
    }

    fn merge_lex_flags_from_header(
        &self,
        lex_flags: &mut LexFlags,
        header: &Header,
        compat_mode: Option<LexCompatibility>,
    ) -> Result<(), Vec<LexerSrcEnvError>> {
        macro_rules! cvt_bool {
            ($key:literal,$field:ident,$errs:ident) => {
                if let Some(header_value) = header.get($key) {
                    match header_value.try_into() {
                        Ok(flag) => {
                            lex_flags.$field = Some(flag);
                        }
                        Err(e) => {
                            $errs.push(e.into());
                        }
                    }
                }
            };
        }

        macro_rules! cvt_num {
            ($key:literal,$field:ident,$typ:ty,$errs:ident) => {
                if let Some(header_value) = header.get($key) {
                    let val: Result<$typ, HeaderError> = header_value.try_into();
                    match val {
                        Ok(num) => {
                            lex_flags.$field = Some(num);
                        }
                        Err(e) => {
                            $errs.push(e.into());
                        }
                    }
                }
            };
        }
        let mut errs = Vec::new();
        let compat_mode = compat_mode.or_else(|| {
            if let Some(HeaderValue(_, val)) = header.get("lrlex.compatible_with") {
                LexCompatibility::try_from(val)
                    .map_err(|e| errs.push(LexerSrcEnvError::HeaderError(e)))
                    .ok()
            } else {
                None
            }
        });
        let compat_flags = match compat_mode {
            Some(LexCompatibility::Posix) => POSIX_LEX_FLAGS,
            Some(LexCompatibility::Grmtools) | None => DEFAULT_LEX_FLAGS,
        };

        merge_lex_flags(&compat_flags, lex_flags);
        cvt_bool!(
            "lrlex.allow_wholeline_comments",
            allow_wholeline_comments,
            errs
        );
        cvt_bool!("lrlex.posix_escapes", posix_escapes, errs);
        cvt_bool!("lrlex.ignore_verbatim_code", ignore_verbatim_code, errs);
        cvt_bool!("regex.dot_matches_new_line", dot_matches_new_line, errs);
        cvt_bool!("regex.multi_line", multi_line, errs);
        cvt_bool!("regex.swap_greed", swap_greed, errs);
        cvt_bool!("regex.ignore_whitespace", ignore_whitespace, errs);
        cvt_bool!("regex.unicode", unicode, errs);
        cvt_bool!("regex.case_insensitive", case_insensitive, errs);
        cvt_bool!("regex.octal", octal, errs);
        cvt_num!("regex.size_limit", size_limit, usize, errs);
        cvt_num!("regex.dfa_size_limit", dfa_size_limit, usize, errs);
        cvt_num!("regex.nest_limit", nest_limit, u32, errs);
        if errs.is_empty() { Ok(()) } else { Err(errs) }
    }

    /// Generates a [LexerDef] from the given sources resolving any unspecified values to their defaults.
    /// Constructs a [LexerBuildEnv] to own it the with the given arguments.
    pub fn build_env(
        self,
        mut args: LexerBuildEnvArgs,
    ) -> Result<LexerBuildEnv<LexerTypesT>, Vec<LexerSrcEnvError>>
    where
        LexerTypesT: LexerTypes,
        usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
        LexerTypesT::StorageT: TryFrom<usize>,
    {
        let mut errs = Vec::new();
        let (header, _) = self.parse_header()?;
        self.merge_lex_flags_from_header(&mut args.lex_flags, &header, args.compat_mode)
            .map_err(|es| errs.extend(es))
            .ok();
        let mod_name = self.resolve_mod_name(&args).map_err(|e| errs.push(e)).ok();
        let lexerkind = match args.lexerkind {
            Some(lexerkind) => Some(lexerkind),
            None => {
                if let Some(HeaderValue(_, lk_val)) = header.get("lrlex.lexerkind") {
                    LexerKind::try_from(lk_val)
                        .map_err(|e| errs.push(e.into()))
                        .ok()
                } else {
                    Some(LexerKind::LRNonStreamingLexer)
                }
            }
        };
        if !errs.is_empty() {
            return Err(errs);
        }
        let mod_name = mod_name.unwrap();
        let lexerkind = lexerkind.unwrap();
        let lexerdef = match lexerkind {
            LexerKind::LRNonStreamingLexer => {
                let lexerdef = LRNonStreamingLexerDef::<LexerTypesT>::new_with_options(
                    self.src,
                    args.lex_flags,
                )
                .map_err(|es| errs.extend(es.into_iter().map(LexerSrcEnvError::LexBuildError)))
                .ok();
                if !errs.is_empty() {
                    return Err(errs);
                }
                lexerdef.unwrap()
            }
        };

        self.check_unused_grmtools_header_values(&lexerdef)
            .map_err(|es| errs.extend(es))
            .ok();

        let warnings_are_errors = args.warnings_are_errors.unwrap_or_else(|| {
            if let Some((_, val)) = lexerdef.header_value_get(
                "lrpar.warnings_are_errors",
                crate::unstable_api::UnstableApi,
            ) {
                bool::try_from(val)
                    .map_err(|e| errs.push(LexerSrcEnvError::HeaderError(e)))
                    .ok()
                    .unwrap_or(args.warnings_are_errors_default)
            } else {
                args.warnings_are_errors_default
            }
        });
        let show_warnings = args.show_warnings.unwrap_or_else(|| {
            if let Some((_, val)) =
                lexerdef.header_value_get("lrpar.show_warnings", crate::unstable_api::UnstableApi)
            {
                bool::try_from(val)
                    .map_err(|e| errs.push(LexerSrcEnvError::HeaderError(e)))
                    .ok()
                    .unwrap_or(args.show_warnings_default)
            } else {
                args.show_warnings_default
            }
        });

        if !errs.is_empty() {
            return Err(errs);
        }
        Ok(LexerBuildEnv {
            mod_name,
            lexerkind,
            visibility: args.visibility,
            lexerdef,
            show_warnings,
            warnings_are_errors,
        })
    }

    /// Checks all the keys staring with grmtools crate prefixes. If any of them are unrecognized returns an error.
    fn check_unused_grmtools_header_values(
        &self,
        lexerdef: &LRNonStreamingLexerDef<LexerTypesT>,
    ) -> Result<(), Vec<LexerSrcEnvError>>
    where
        LexerTypesT::StorageT: TryFrom<usize>,
    {
        let mut errs = Vec::new();
        errs.extend(
            lexerdef
                .iter_header_keys_for_prefix("lrlex")
                .filter(|(key, _)| !LRLEX_KEYS.contains(key))
                .map(|(s, span)| {
                    LexerSrcEnvError::HeaderError(HeaderError {
                        kind: HeaderErrorKind::InvalidKey {
                            key: s.to_string(),
                            reason: "unrecognized key",
                        },
                        locations: vec![span],
                    })
                }),
        );
        errs.extend(
            lexerdef
                .iter_header_keys_for_prefix("regex")
                .filter(|(key, _)| !REGEX_KEYS.contains(key))
                .map(|(s, span)| {
                    LexerSrcEnvError::HeaderError(HeaderError {
                        kind: HeaderErrorKind::InvalidKey {
                            key: s.to_string(),
                            reason: "unrecognized key",
                        },
                        locations: vec![span],
                    })
                }),
        );
        errs.extend(
            lexerdef
                .iter_header_keys_for_prefix("lrpar")
                .map(|(s, span)| {
                    LexerSrcEnvError::HeaderError(HeaderError {
                        kind: HeaderErrorKind::InvalidKey {
                            key: s.to_string(),
                            reason: "lrlex does not support keys with the lrpar prefix",
                        },
                        locations: vec![span],
                    })
                }),
        );
        errs.extend(
            lexerdef
                .iter_header_keys_for_prefix("cfgrammar")
                .map(|(s, span)| {
                    LexerSrcEnvError::HeaderError(HeaderError {
                        kind: HeaderErrorKind::InvalidKey {
                            key: s.to_string(),
                            reason: "lrlex does not support keys with the cfgrammar prefix",
                        },
                        locations: vec![span],
                    })
                }),
        );
        if !errs.is_empty() {
            return Err(errs);
        }
        Ok(())
    }
}

#[non_exhaustive]
#[derive(Debug)]
/// Errors produced by the build environment.
pub enum LexerBuildEnvError {}

impl fmt::Display for LexerBuildEnvError {
    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Ok(())
    }
}

impl<LexerTypesT> LexerBuildEnv<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
    LexerTypesT::StorageT: TryFrom<usize>,
{
    /// Returns the [LexerKind]
    pub fn lexerkind(&self) -> &LexerKind {
        &self.lexerkind
    }

    /// Returns the module name.
    pub fn mod_name(&self) -> &String {
        &self.mod_name
    }

    /// Returns whether warnings should be shown.
    pub fn show_warnings(&self) -> bool {
        self.show_warnings
    }

    /// Returns whether warnings should be treated as errors.
    pub fn warnings_are_errors(&self) -> bool {
        self.warnings_are_errors
    }

    /// Borrows the [LRNonStreamingLexerDef]
    pub fn lexerdef(&self) -> &LRNonStreamingLexerDef<LexerTypesT> {
        &self.lexerdef
    }

    /// Borrows the [LRNonStreamingLexerDef] mutably.
    pub fn lexerdef_mut(&mut self) -> &mut LRNonStreamingLexerDef<LexerTypesT> {
        &mut self.lexerdef
    }

    /// Returns the lex flags
    pub fn lex_flags(&self) -> &LexFlags {
        self.lexerdef.lex_flags()
    }

    /// Constructs and returns a code generator for this build environment.
    pub fn code_generator(
        &self,
        rule_ids_map: Option<HashMap<String, LexerTypesT::StorageT>>,
        timestamp: &str,
    ) -> Result<LexerCodegen<LexerTypesT>, LexerBuildEnvError> {
        Ok(LexerCodegen {
            rule_ids_map,
            timestamp: timestamp.to_string(),
        })
    }

    /// When finished with the build_env, gives the caller ownership of all the build env artifacts.
    pub fn finish(self) -> LexerBuildEnvBundle<LexerTypesT> {
        LexerBuildEnvBundle {
            lexerdef: self.lexerdef,
        }
    }
}

#[non_exhaustive]
/// Errors produced during code generation.
pub enum LexerCodegenError {
    InvalidRustIdentifierModName { mod_name: String, error: syn::Error },
}

impl fmt::Display for LexerCodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&match self {
            Self::InvalidRustIdentifierModName { mod_name, error } => {
                format!("mod_name '{mod_name}' is not a valid rust identifier due to '{error}'")
            }
        })
    }
}

impl<LexerTypesT> LexerCodegen<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
    LexerTypesT::StorageT: TryFrom<usize> + ToTokens,
{
    /// Returns the rule ids map if given.
    pub fn rule_ids_map(&self) -> Option<&HashMap<String, LexerTypesT::StorageT>> {
        self.rule_ids_map.as_ref()
    }

    fn gen_mod_name(
        &self,
        build_env: &LexerBuildEnv<LexerTypesT>,
    ) -> Result<Ident, LexerCodegenError> {
        syn::parse_str::<proc_macro2::Ident>(build_env.mod_name()).map_err(|e| {
            LexerCodegenError::InvalidRustIdentifierModName {
                mod_name: build_env.mod_name().clone(),
                error: e,
            }
        })
    }

    fn gen_lex_flags_decl(&self, build_env: &LexerBuildEnv<LexerTypesT>) -> TokenStream {
        let LexFlags {
            allow_wholeline_comments,
            dot_matches_new_line,
            multi_line,
            octal,
            posix_escapes,
            case_insensitive,
            unicode,
            swap_greed,
            ignore_verbatim_code,
            ignore_whitespace,
            size_limit,
            dfa_size_limit,
            nest_limit,
        } = build_env.lex_flags();
        let allow_wholeline_comments = QuoteOption(allow_wholeline_comments.as_ref());
        let dot_matches_new_line = QuoteOption(dot_matches_new_line.as_ref());
        let multi_line = QuoteOption(multi_line.as_ref());
        let octal = QuoteOption(octal.as_ref());
        let posix_escapes = QuoteOption(posix_escapes.as_ref());
        let case_insensitive = QuoteOption(case_insensitive.as_ref());
        let unicode = QuoteOption(unicode.as_ref());
        let swap_greed = QuoteOption(swap_greed.as_ref());
        let ignore_whitespace = QuoteOption(ignore_whitespace.as_ref());
        let ignore_verbatim_code = QuoteOption(ignore_verbatim_code.as_ref());
        let size_limit = QuoteOption(size_limit.as_ref());
        let dfa_size_limit = QuoteOption(dfa_size_limit.as_ref());
        let nest_limit = QuoteOption(nest_limit.as_ref());

        // Code gen for the lexerdef() `lex_flags` variable.
        quote! {
            let mut lex_flags = ::lrlex::DEFAULT_LEX_FLAGS;
            lex_flags.allow_wholeline_comments = #allow_wholeline_comments.or(::lrlex::DEFAULT_LEX_FLAGS.allow_wholeline_comments);
            lex_flags.dot_matches_new_line = #dot_matches_new_line.or(::lrlex::DEFAULT_LEX_FLAGS.dot_matches_new_line);
            lex_flags.multi_line = #multi_line.or(::lrlex::DEFAULT_LEX_FLAGS.multi_line);
            lex_flags.octal = #octal.or(::lrlex::DEFAULT_LEX_FLAGS.octal);
            lex_flags.posix_escapes = #posix_escapes.or(::lrlex::DEFAULT_LEX_FLAGS.posix_escapes);
            lex_flags.case_insensitive = #case_insensitive.or(::lrlex::DEFAULT_LEX_FLAGS.case_insensitive);
            lex_flags.unicode = #unicode.or(::lrlex::DEFAULT_LEX_FLAGS.unicode);
            lex_flags.swap_greed = #swap_greed.or(::lrlex::DEFAULT_LEX_FLAGS.swap_greed);
            lex_flags.ignore_verbatim_code = #ignore_verbatim_code.or(::lrlex::DEFAULT_LEX_FLAGS.ignore_verbatim_code);
            lex_flags.ignore_whitespace = #ignore_whitespace.or(::lrlex::DEFAULT_LEX_FLAGS.ignore_whitespace);
            lex_flags.size_limit = #size_limit.or(::lrlex::DEFAULT_LEX_FLAGS.size_limit);
            lex_flags.dfa_size_limit = #dfa_size_limit.or(::lrlex::DEFAULT_LEX_FLAGS.dfa_size_limit);
            lex_flags.nest_limit = #nest_limit.or(::lrlex::DEFAULT_LEX_FLAGS.nest_limit);
            let lex_flags = lex_flags;
        }
    }

    fn gen_rules_val(&self, build_env: &LexerBuildEnv<LexerTypesT>) -> TokenStream {
        let rules = build_env.lexerdef.iter_rules().map(|r| {
            let tok_id = QuoteOption(r.tok_id);
            let n = QuoteOption(r.name().map(QuoteToString));
            let target_state = QuoteOption(r.target_state().map(|(x, y)| QuoteTuple((x, y))));
            let n_span = r.name_span();
            let regex = QuoteToString(&r.re_str);
            let start_states = r.start_states();
            // Code gen to construct a rule.
            //
            // We cannot `impl ToToken for Rule` because `Rule` never stores `lex_flags`,
            // Thus we reference the local lex_flags variable bound earlier.
            quote! {
                Rule::new(::lrlex::unstable_api::InternalPublicApi, #tok_id, #n, #n_span, #regex,
                        vec![#(#start_states),*], #target_state, &lex_flags).unwrap()
            }
        });
        // Code gen for `lexerdef()`s rules and the stack of `start_states`.
        quote! {
            let rules = vec![#(#rules),*];
        }
    }

    fn gen_start_states_val(&self, build_env: &LexerBuildEnv<LexerTypesT>) -> TokenStream {
        let start_states = build_env.lexerdef.iter_start_states();
        quote! {
            let start_states: Vec<StartState> = vec![#(#start_states),*];
        }
    }

    fn gen_lexerdef_ty(&self, build_env: &LexerBuildEnv<LexerTypesT>) -> TokenStream {
        match build_env.lexerkind() {
            LexerKind::LRNonStreamingLexer => {
                quote!(::lrlex::LRNonStreamingLexerDef)
            }
        }
    }

    fn gen_instantiate_lexerdef(&self, build_env: &LexerBuildEnv<LexerTypesT>) -> TokenStream {
        let lexerdef_ty = self.gen_lexerdef_ty(build_env);
        quote! {
            #lexerdef_ty::from_rules(start_states, rules)
        }
    }

    fn gen_token_consts(&self) -> TokenStream {
        let mut token_consts = TokenStream::new();
        if let Some(rim) = self.rule_ids_map() {
            let mut rim_sorted = Vec::from_iter(rim.iter());
            rim_sorted.sort_by_key(|(k, _)| *k);
            for (name, id) in rim_sorted {
                if RE_TOKEN_ID.is_match(name) {
                    let tok_ident = format_ident!("N_{}", name.to_ascii_uppercase());
                    let storaget =
                        str::parse::<TokenStream>(type_name::<LexerTypesT::StorageT>()).unwrap();
                    // Code gen for the constant token values.
                    let tok_const = quote! {
                        #[allow(dead_code)]
                        pub const #tok_ident: #storaget = #id;
                    };
                    token_consts.extend(tok_const)
                }
            }
        }
        token_consts
    }

    fn generate_lex_module(
        &self,
        build_env: &LexerBuildEnv<LexerTypesT>,
    ) -> Result<TokenStream, LexerCodegenError> {
        let mod_name = self.gen_mod_name(build_env)?;
        let mut lexerdef_func_impl = self.gen_lex_flags_decl(build_env);
        lexerdef_func_impl.append_all(self.gen_start_states_val(build_env));
        lexerdef_func_impl.append_all(self.gen_rules_val(build_env));
        // Code gen for the lexerdef() return value referencing variables bound earlier.
        lexerdef_func_impl.append_all(self.gen_instantiate_lexerdef(build_env));
        let lexerdef_ty = self.gen_lexerdef_ty(build_env);
        let token_consts = self.gen_token_consts();
        let token_consts = token_consts.into_iter();
        let lexerdef_param = str::parse::<TokenStream>(type_name::<LexerTypesT>()).unwrap();
        let mod_vis = &build_env.visibility;
        // Code gen for the generated module.
        Ok(quote! {
            #mod_vis mod #mod_name {
                use ::lrlex::{LexerDef, Rule, StartState};
                #[allow(dead_code)]
                pub fn lexerdef() -> #lexerdef_ty<#lexerdef_param> {
                    #lexerdef_func_impl
                }

                #(#token_consts)*
            }
        })
    }

    /// Generates a rust source [String] representation of a lexer.
    pub fn generate(
        &self,
        build_env: &LexerBuildEnv<LexerTypesT>,
    ) -> Result<String, LexerCodegenError> {
        // Try and run a code formatter on the generated code.
        let unformatted = self.generate_lex_module(build_env)?.to_string();
        let mut outs = String::new();
        // Record the time that this version of lrlex was built. If the source code changes and rustc
        // forces a recompile, this will change this value, causing anything which depends on this
        // build of lrlex to be recompiled too.
        let timestamp = &self.timestamp;
        write!(outs, "// lrlex build time: {}\n\n", quote!(#timestamp),).ok();
        outs.push_str(
            &syn::parse_str(&unformatted)
                .map(|syntax_tree| prettyplease::unparse(&syntax_tree))
                .unwrap_or(unformatted),
        );
        Ok(outs)
    }

    /// When finished with the code generator, gives the caller ownership of all the artifacts built for this phase.
    pub fn finish(self) -> LexerCodegenBundle<LexerTypesT> {
        LexerCodegenBundle {
            _phantom_token: PhantomData,
        }
    }
}

/// The quote impl of `ToTokens` for `Option` prints an empty string for `None`
/// and the inner value for `Some(inner_value)`.
///
/// This wrapper instead emits both `Some` and `None` variants.
/// See: [quote #20](https://github.com/dtolnay/quote/issues/20)
struct QuoteOption<T>(Option<T>);

impl<T: ToTokens> ToTokens for QuoteOption<T> {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        tokens.append_all(match self.0 {
            Some(ref t) => quote! { ::std::option::Option::Some(#t) },
            None => quote! { ::std::option::Option::None },
        });
    }
}

/// The wrapped `&str` value will be emitted with a call to `to_string()`
struct QuoteToString<'a>(&'a str);

impl ToTokens for QuoteToString<'_> {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let x = &self.0;
        tokens.append_all(quote! { #x.to_string() });
    }
}

/// This wrapper adds a missing impl of `ToTokens` for tuples.
/// For a tuple `(a, b)` emits `(a.to_tokens(), b.to_tokens())`
struct QuoteTuple<T>(T);

impl<A: ToTokens, B: ToTokens> ToTokens for QuoteTuple<(A, B)> {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let (a, b) = &self.0;
        tokens.append_all(quote!((#a, #b)));
    }
}

fn merge_lex_flags(src: &LexFlags, dest: &mut LexFlags) {
    macro_rules! merge_field {
        ($field:ident) => {
            dest.$field = dest.$field.or(src.$field)
        };
    }

    merge_field!(allow_wholeline_comments);
    merge_field!(posix_escapes);
    merge_field!(ignore_verbatim_code);
    merge_field!(dot_matches_new_line);
    merge_field!(multi_line);
    merge_field!(octal);
    merge_field!(swap_greed);
    merge_field!(ignore_whitespace);
    merge_field!(unicode);
    merge_field!(case_insensitive);
    merge_field!(size_limit);
    merge_field!(dfa_size_limit);
    merge_field!(nest_limit);
}
