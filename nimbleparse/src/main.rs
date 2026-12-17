use cfgrammar::{
    RIdx, Span, TIdx,
    header::Value,
    yacc::{YaccGrammar, YaccKind, YaccOriginalActionKind, ast::ASTWithValidityInfo},
};
use getopts::Options;
use lrlex::{
    DefaultLexerTypes, LRLexError, LRNonStreamingLexerDef, LexerDef,
    codegen::{
        LexerBuildEnvArgs, LexerBuildEnvBundle, LexerCodegenBundle, LexerSrcEnv, LexerSrcEnvError,
    },
};
use lrpar::{
    Lexeme, LexerTypes,
    codegen::{
        ParserBuildEnvArgs, ParserBuildEnvBundle, ParserBuildEnvError, ParserCodegenBundle,
        ParserSrcEnv, ParserSrcEnvError,
    },
    diagnostics::{DiagnosticFormatter, SpannedDiagnosticFormatter},
    parser::{RTParserBuilder, RecoveryKind},
};
use lrtable::{LRTable, StateTable};
use num_traits::ToPrimitive as _;
use num_traits::{AsPrimitive, PrimInt, Unsigned};
use std::{
    collections::HashMap,
    env,
    error::Error,
    fmt,
    fmt::Write,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
    process,
};
use time::{OffsetDateTime, format_description::well_known::Rfc3339};

/// A generic parse tree.
#[derive(Debug, Clone, PartialEq)]
pub enum Node<LexemeT: Lexeme<StorageT>, StorageT> {
    /// Terminals store a single lexeme.
    Term { lexeme: LexemeT },
    /// Nonterminals reference a rule and have zero or more `Node`s as children.
    Nonterm {
        ridx: RIdx<StorageT>,
        nodes: Vec<Node<LexemeT, StorageT>>,
    },
}

impl<LexemeT: Lexeme<StorageT>, StorageT: 'static + PrimInt + Unsigned> Node<LexemeT, StorageT>
where
    usize: AsPrimitive<StorageT>,
{
    /// Return a pretty-printed version of this node.
    pub fn pp(&self, grm: &YaccGrammar<StorageT>, input: &str) -> String {
        let mut st = vec![(0, self)]; // Stack of (indent level, node) pairs
        let mut s = String::new();
        while let Some((indent, e)) = st.pop() {
            for _ in 0..indent {
                s.push(' ');
            }
            match *e {
                Node::Term { lexeme } => {
                    let tidx = TIdx(lexeme.tok_id());
                    let tn = grm.token_name(tidx).unwrap();
                    let lt = &input[lexeme.span().start()..lexeme.span().end()];
                    writeln!(s, "{} {}", tn, lt).ok();
                }
                Node::Nonterm { ridx, ref nodes } => {
                    writeln!(s, "{}", grm.rule_name_str(ridx)).ok();
                    for x in nodes.iter().rev() {
                        st.push((indent + 1, x));
                    }
                }
            }
        }
        s
    }
}

const WARNING: &str = "[Warning]";
const ERROR: &str = "[Error]";

fn usage(prog: &str, msg: &str) -> ! {
    let path = Path::new(prog);
    let leaf = match path.file_name() {
        Some(m) => m.to_str().unwrap(),
        None => "lrpar",
    };
    if !msg.is_empty() {
        eprintln!("{}", msg);
    }
    eprintln!(
        "Usage: {} [-r <cpctplus|none>] [-y <eco|grmtools|original>] [-dq] <lexer.l> <parser.y> <input files> ...",
        leaf
    );
    process::exit(1);
}

fn read_file<P: AsRef<Path>>(path: P) -> String {
    let mut f = match File::open(&path) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("Can't open file {}: {}", path.as_ref().display(), e);
            process::exit(1);
        }
    };
    let mut s = String::new();
    f.read_to_string(&mut s).unwrap();
    s
}

/// Indents a multi-line string and trims any trailing newline.
/// This currently assumes that indentation on blank lines does not matter.
///
/// The algorithm used by this function is:
/// 1. Prefix `s` with the indentation, indenting the first line.
/// 2. Trim any trailing newlines.
/// 3. Replace all newlines with `\n{indent}`` to indent all lines after the first.
///
/// It is plausible that we should a step 4, but currently do not:
/// 4. Replace all `\n{indent}\n` with `\n\n`
fn indent(indent: &str, s: &str) -> String {
    format!("{indent}{}\n", s.trim_end_matches('\n')).replace('\n', &format!("\n{}", indent))
}

#[allow(clippy::type_complexity)]
pub fn set_rule_ids<LexerTypesT: LexerTypes<StorageT = u32>, LT: LexerDef<LexerTypesT>>(
    lexerdef: &mut LT,
    grm: &YaccGrammar,
) -> (
    Option<Vec<Span>>,
    Option<Vec<Span>>,
    HashMap<String, LexerTypesT::StorageT>,
)
where
    usize: num_traits::AsPrimitive<LexerTypesT::StorageT>,
{
    let rule_ids = grm
        .tokens_map()
        .iter()
        .map(|(&n, &i)| (n, usize::from(i).to_u32().unwrap()))
        .collect::<std::collections::HashMap<&str, u32>>();
    let (missing_from_lexer, missing_from_parser) = lexerdef.set_rule_ids_spanned(&rule_ids);
    let missing_from_lexer = missing_from_lexer.map(|tokens| {
        tokens
            .iter()
            .map(|name| {
                grm.token_span(*grm.tokens_map().get(name).unwrap())
                    .expect("Given token should have a span")
            })
            .collect::<Vec<_>>()
    });

    let missing_from_parser =
        missing_from_parser.map(|tokens| tokens.iter().map(|(_, span)| *span).collect::<Vec<_>>());
    let rule_ids = rule_ids
        .into_iter()
        .map(|(key, val)| (key.to_string(), val))
        .collect::<HashMap<String, LexerTypesT::StorageT>>();
    (missing_from_lexer, missing_from_parser, rule_ids)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let prog = &args[0];
    let matches = match Options::new()
        .optflag("h", "help", "")
        .optflag("q", "quiet", "Don't print warnings such as conflicts")
        .optflag("d", "dump-state-graph", "Print the parser state graph")
        .optopt(
            "r",
            "recoverer",
            "Recoverer to be used (default: cpctplus unless specified in grammar)",
            "cpctplus|none",
        )
        .optopt(
            "y",
            "yaccvariant",
            "Yacc variant to be parsed (default: None unless specified in grammar)",
            "eco|original|grmtools",
        )
        .parse(&args[1..])
    {
        Ok(m) => m,
        Err(f) => usage(prog, f.to_string().as_str()),
    };

    if matches.opt_present("h") {
        usage(prog, "");
    }

    let dump_state_graph = matches.opt_present("d");
    let quiet = matches.opt_present("q");
    let rk_arg = matches.opt_str("r").map(|s| match &*s.to_lowercase() {
        "cpctplus" => RecoveryKind::CPCTPlus,
        "none" => RecoveryKind::None,
        _ => usage(prog, &format!("Unknown recoverer '{}'.", s)),
    });
    let yk_arg = matches.opt_str("y").map(|s| match &*s.to_lowercase() {
        "eco" => YaccKind::Eco,
        "grmtools" => YaccKind::Grmtools,
        "original" => YaccKind::Original(YaccOriginalActionKind::GenericParseTree),
        _ => usage(prog, &format!("Unknown Yacc variant '{}'.", s)),
    });
    let args_len = matches.free.len();
    if args_len < 2 {
        usage(prog, "Too few arguments given.");
    }

    let lex_l_path = PathBuf::from(&matches.free[0]);
    let lex_src = read_file(&lex_l_path);
    let lex_diag = SpannedDiagnosticFormatter::new(&lex_src, &lex_l_path);
    let mut lex_build_env = match LexerSrcEnv::<DefaultLexerTypes<u32>>::new(
        &lex_src,
        Some(&lex_l_path),
        lrlex::unstable_api::UnstableApi,
    )
    .build_env(LexerBuildEnvArgs::new())
    {
        Ok(build_env) => build_env,
        Err(es) => {
            for e in es {
                match e {
                    LexerSrcEnvError::HeaderError(e) => {
                        eprintln!("{}", indent("    ", &lex_diag.format_error(e).to_string()));
                    }
                    LexerSrcEnvError::LexBuildError(e) => {
                        eprintln!("{}", indent("    ", &lex_diag.format_error(e).to_string()));
                    }
                    e => {
                        eprintln!("{}", indent("    ", &e.to_string()));
                    }
                }
            }
            process::exit(1)
        }
    };
    let lexerdef = lex_build_env.lexerdef_mut();
    let yacc_y_path = PathBuf::from(&matches.free[1]);
    let yacc_src = read_file(&yacc_y_path);
    let yacc_diag = SpannedDiagnosticFormatter::new(&yacc_src, &yacc_y_path);
    // We'll use the codegen process to parse and validate the %grmtools section.
    let yacc_build_env = ParserSrcEnv::<DefaultLexerTypes<u32>>::new(
        &yacc_src,
        Some(&yacc_y_path),
        lrpar::unstable_api::UnstableApi,
    )
    .yacckind(yk_arg)
    .recoverer(rk_arg)
    .build_env(ParserBuildEnvArgs::new(lrpar::unstable_api::UnstableApi));
    if let Err(es) = &yacc_build_env {
        for e in es {
            match e {
                ParserSrcEnvError::HeaderError(e) => {
                    eprintln!("{ERROR}{}", yacc_diag.file_location_msg("", None));
                    eprintln!(
                        "{}",
                        indent("    ", &yacc_diag.format_error(e.clone()).to_string())
                    );
                }
                ParserSrcEnvError::YaccGrammarWarning(e) => {
                    eprintln!("{ERROR}{}", yacc_diag.file_location_msg("", None));
                    eprintln!(
                        "{}",
                        indent("    ", &yacc_diag.format_warning(e.clone()).to_string())
                    );
                }
                e => {
                    eprintln!("{}", e);
                }
            }
            eprintln!("{}", e);
        }
        std::process::exit(1);
    }
    let yacc_build_env = yacc_build_env.unwrap();
    let warnings = yacc_build_env.warnings();
    let codegen = yacc_build_env.code_generator("");
    if let Err(e) = &codegen {
        match e {
            ParserBuildEnvError::YaccGrammarErrors(errs) => {
                eprintln!("{ERROR}{}", yacc_diag.file_location_msg("", None));
                for e in errs {
                    eprintln!(
                        "{}",
                        indent("    ", &yacc_diag.format_error(e.clone()).to_string())
                    );
                }
                if !warnings.is_empty() {
                    eprintln!("{WARNING}{}", yacc_diag.file_location_msg("", None));
                    for w in warnings {
                        eprintln!("{}", indent("    ", &yacc_diag.format_warning(w)));
                    }
                }
            }
            e => {
                eprintln!("{}", e);
            }
        }
        process::exit(1);
    }
    let codegen = codegen.unwrap();
    if !warnings.is_empty() && !(quiet || yacc_build_env.show_warnings()) {
        eprintln!("{WARNING}{}", yacc_diag.file_location_msg("", None));
        for w in warnings {
            eprintln!("{}", indent("    ", &yacc_diag.format_warning(w)));
        }
    }
    let recoverykind = yacc_build_env.recoverer();
    let ParserCodegenBundle { grm, lrtable, .. } = codegen.finish();
    let LRTable {
        sgraph,
        stable,
        conflicts,
        ..
    } = lrtable;
    let ParserBuildEnvBundle {
        ast_with_validity_info,
        ..
    } = yacc_build_env.finish();
    if dump_state_graph {
        println!("Stategraph:\n{}\n", sgraph.pp_core_states(&grm));
    }

    if !quiet && conflicts.has_conflicts() {
        let c = &conflicts;
        let pp_rr = if let Some(i) = grm.expectrr() {
            i != c.rr_len()
        } else {
            0 != c.rr_len()
        };
        let pp_sr = if let Some(i) = grm.expect() {
            i != c.sr_len()
        } else {
            0 != c.sr_len()
        };
        if pp_rr {
            println!("{}", c.pp_rr(&grm));
        }
        if pp_sr {
            println!("{}", c.pp_sr(&grm));
        }
        if (pp_rr || pp_sr) && !dump_state_graph {
            println!("Stategraph:\n{}\n", sgraph.pp_core_states(&grm));
        }
        eprintln!(
            "{}",
            yacc_diag.format_conflicts::<DefaultLexerTypes<u32>>(
                &grm,
                ast_with_validity_info.ast(),
                c,
                &sgraph,
                &stable,
            )
        );
    }

    let (missing_from_lexer, missing_from_parser, rule_ids) = set_rule_ids(lexerdef, &grm);
    {
        let mut found_error = false;
        if let Some(token_spans) = missing_from_lexer {
            let warning_prefix = if lex_build_env.warnings_are_errors() {
                ERROR
            } else {
                WARNING
            };
            let warn_indent = " ".repeat(warning_prefix.len());
            if lex_build_env.warnings_are_errors() || !(quiet || lex_build_env.show_warnings()) {
                eprintln!(
                    "{warning_prefix} these tokens are not referenced in the lexer but defined as follows"
                );
                eprintln!(
                    "{warn_indent} {}",
                    yacc_diag.file_location_msg("in the grammar", None)
                );
                for span in token_spans {
                    eprintln!(
                        "{}",
                        yacc_diag.underline_span_with_text(
                            span,
                            "Missing from lexer".to_string(),
                            '^'
                        )
                    );
                }
                eprintln!();
                found_error = lex_build_env.warnings_are_errors();
            }
        }
        if let Some(token_spans) = missing_from_parser {
            let err_indent = " ".repeat(ERROR.len());
            eprintln!(
                "{ERROR} these tokens are not referenced in the grammar but defined as follows"
            );
            eprintln!(
                "{err_indent} {}",
                lex_diag.file_location_msg("in the lexer", None)
            );
            for span in token_spans {
                eprintln!(
                    "{}",
                    lex_diag.underline_span_with_text(span, "Missing from parser".to_string(), '^')
                );
            }
            found_error = true;
        }
        if found_error {
            process::exit(1);
        }
    }
    let now = OffsetDateTime::now_utc();
    let timestamp = now.format(&Rfc3339).expect("failed to format timestamp");
    let lex_codegen = match lex_build_env.code_generator(Some(rule_ids), &timestamp) {
        Ok(lex_codegen) => lex_codegen,
        Err(e) => {
            eprintln!("{}", e);
            process::exit(1);
        }
    };
    let LexerCodegenBundle { .. } = lex_codegen.finish();
    let LexerBuildEnvBundle { lexerdef, .. } = lex_build_env.finish();
    let parser_build_ctxt = ParserBuildCtxt {
        ast_with_validity_info,
        lexerdef,
        grm,
        stable,
        yacc_y_path,
        recoverykind,
    };

    if matches.free.len() == 3 {
        let input_path = PathBuf::from(&matches.free[2]);
        // If there is only one input file we want to print the generic parse tree.
        // We also want to handle `-` as stdin.
        let input = if &matches.free[2] == "-" {
            let mut s = String::new();
            std::io::stdin().read_to_string(&mut s).unwrap();
            s
        } else {
            read_file(&matches.free[2])
        };
        if let Err(e) = parser_build_ctxt.parse_string(input_path, input) {
            eprintln!("{}", e);
            process::exit(1);
        }
    } else if let Err(e) = parser_build_ctxt.parse_many(&matches.free[2..]) {
        eprintln!("{}", e);
        process::exit(1);
    }
}

struct ParserBuildCtxt<LexerTypesT>
where
    LexerTypesT: LexerTypes,
    usize: AsPrimitive<LexerTypesT::StorageT>,
{
    ast_with_validity_info: ASTWithValidityInfo,
    lexerdef: LRNonStreamingLexerDef<LexerTypesT>,
    grm: YaccGrammar<LexerTypesT::StorageT>,
    yacc_y_path: PathBuf,
    stable: StateTable<LexerTypesT::StorageT>,
    recoverykind: RecoveryKind,
}

#[derive(Debug)]
enum NimbleparseError {
    Source {
        // We could consider including the source text here and
        // using the span error formatting machinery.
        src_path: PathBuf,
        errs: Vec<String>,
    },
    Glob(glob::GlobError),
    Pattern(glob::PatternError),
    Other(Box<dyn Error>),
}

impl From<glob::GlobError> for NimbleparseError {
    fn from(it: glob::GlobError) -> Self {
        NimbleparseError::Glob(it)
    }
}

impl From<Box<dyn Error>> for NimbleparseError {
    fn from(it: Box<dyn Error>) -> Self {
        NimbleparseError::Other(it)
    }
}

impl From<glob::PatternError> for NimbleparseError {
    fn from(it: glob::PatternError) -> Self {
        NimbleparseError::Pattern(it)
    }
}

impl Error for NimbleparseError {}

impl fmt::Display for NimbleparseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Source { src_path, errs } => {
                writeln!(f, "While parsing {}:", src_path.display())?;
                for e in errs {
                    writeln!(f, "{}", e)?
                }
                Ok(())
            }
            Self::Glob(e) => {
                write!(f, "{}", e)
            }
            Self::Pattern(e) => {
                write!(f, "{}", e)
            }
            Self::Other(e) => {
                write!(f, "{}", e)
            }
        }
    }
}

impl<LexerTypesT> ParserBuildCtxt<LexerTypesT>
where
    LexerTypesT: LexerTypes<LexErrorT = LRLexError>,
    usize: AsPrimitive<LexerTypesT::StorageT>,
    LexerTypesT::StorageT: TryFrom<usize>,
{
    fn parse_string(self, input_path: PathBuf, input_src: String) -> Result<(), NimbleparseError> {
        let lexer = self.lexerdef.lexer(&input_src);
        let pb = RTParserBuilder::new(&self.grm, &self.stable).recoverer(self.recoverykind);
        let (pt, errs) = pb.parse_map(&lexer, &|lexeme| Node::Term { lexeme }, &|ridx, nodes| {
            Node::Nonterm { ridx, nodes }
        });
        match pt {
            Some(pt) => println!("{}", pt.pp(&self.grm, &input_src)),
            None => println!("Unable to repair input sufficiently to produce parse tree.\n"),
        }
        if !errs.is_empty() {
            return Err(NimbleparseError::Source {
                src_path: input_path,
                errs: errs
                    .iter()
                    .map(|e| e.pp(&lexer, &|t| self.grm.token_epp(t)))
                    .collect::<Vec<_>>(),
            });
        }
        Ok(())
    }

    fn parse_many(self, input_paths: &[String]) -> Result<(), NimbleparseError> {
        let mut paths = Vec::new();
        if !input_paths.is_empty() {
            paths.extend(
                input_paths
                    .iter()
                    .map(PathBuf::from)
                    .collect::<Vec<PathBuf>>(),
            );
        } else {
            // If given no input paths, try to find some with `test_files` in the header.
            match self.ast_with_validity_info.header_value_get(
                "lrpar.test_files",
                // To enable this unstable api from an external crate see the `_unstable_api feature`,
                cfgrammar::unstable_api::UnstableApi,
            ) {
                Some((_, Value::Array(test_globs, _))) => {
                    for setting in test_globs {
                        match setting {
                            Value::String(s, _) => {
                                if let Some(yacc_y_path_dir) = self.yacc_y_path.parent() {
                                    let joined = yacc_y_path_dir.join(s);
                                    let joined = joined.as_os_str().to_str();
                                    if let Some(s) = joined {
                                        let mut glob_paths = glob::glob(s)?.peekable();
                                        if glob_paths.peek().is_none() {
                                            return Err(NimbleparseError::Other(
                                                format!(
                                                    "'lrpar.test_files' glob '{}' matched no paths",
                                                    s
                                                )
                                                .to_string()
                                                .into(),
                                            ));
                                        }
                                        for path in glob_paths {
                                            let path = path?;
                                            if let Some(ext) = path.extension()
                                                && let Some(ext) = ext.to_str()
                                                && ext.starts_with("grm")
                                            {
                                                Err(NimbleparseError::Other(
                                                        "lrpar.test_files extensions beginning with `grm` are reserved."
                                                        .into(),
                                                    ))?
                                            }
                                            paths.push(path);
                                        }
                                    } else {
                                        return Err(NimbleparseError::Other(
                                        format!(
                                            "Unable to convert joined path to str {} with glob '{}'",
                                            self.yacc_y_path.display(),
                                            s
                                        )
                                        .into(),
                                    ));
                                    }
                                } else {
                                    return Err(NimbleparseError::Other(
                                        format!(
                                            "Unable to find parent path for {}",
                                            self.yacc_y_path.display()
                                        )
                                        .into(),
                                    ));
                                }
                            }

                            _ => {
                                return Err(NimbleparseError::Other(
                                    "Expected string values in `lrpar.test_files`".into(),
                                ));
                            }
                        }
                    }
                }
                Some(_) => {
                    return Err(NimbleparseError::Other(
                        "Expected Array of string values in `lrpar.test_files`".into(),
                    ));
                }
                None => {
                    return Err(NimbleparseError::Other(
                        "Missing <input file> argument".into(),
                    ));
                }
            }
        };
        if paths.is_empty() {
            return Err(NimbleparseError::Other(
                "Missing <input file> argument".into(),
            ));
        }
        let pb = RTParserBuilder::new(&self.grm, &self.stable).recoverer(self.recoverykind);
        // Actually parse the given arguments or the `lrpar.test_files` specified in the grammar.
        for input_path in paths {
            let input = read_file(&input_path);
            let lexer = self.lexerdef.lexer(&input);
            let (pt, errs) =
                pb.parse_map(&lexer, &|lexeme| Node::Term { lexeme }, &|ridx, nodes| {
                    Node::Nonterm { ridx, nodes }
                });
            if errs.is_empty() && pt.is_some() {
                // Since we're parsing many files, don't output all of their parse trees, just print the file name.
                println!("parsed: {}", input_path.display())
            } else {
                if pt.is_none() {
                    eprintln!(
                        "Unable to repair input at '{}' sufficiently to produce parse tree.\n",
                        input_path.display()
                    );
                }
                return Err(NimbleparseError::Source {
                    src_path: input_path,
                    errs: errs
                        .iter()
                        .map(|e| e.pp(&lexer, &|t| self.grm.token_epp(t)))
                        .collect::<Vec<_>>(),
                });
            }
        }
        Ok(())
    }
}
