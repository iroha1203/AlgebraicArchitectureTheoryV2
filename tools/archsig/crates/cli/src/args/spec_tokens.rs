//! コマンド仕様ベースのトークン解析・リテラル／CSV／境界パース補助。

use super::{next_val, reject_inline_val, split_flag_token};
use crate::spec::{CommandSpec, FlagArity, find_command_spec};
use archsig_ir::{IrError, IrResult};
use std::collections::BTreeSet;

#[derive(Clone, Debug)]
pub(super) enum RawFlagVal {
    Present,
    Str(String),
    List(Vec<String>),
    BoolVal(bool),
}

impl RawFlagVal {
    pub(super) fn as_str(&self) -> &str {
        match self {
            Self::Str(s) => s.as_str(),
            _ => unreachable!("expected string flag value"),
        }
    }

    pub(super) fn into_string(self) -> String {
        match self {
            Self::Str(s) => s,
            _ => unreachable!("expected string flag value"),
        }
    }

    pub(super) fn into_list(self) -> Vec<String> {
        match self {
            Self::List(v) => v,
            _ => unreachable!("expected list flag value"),
        }
    }

    pub(super) fn as_bool(&self) -> bool {
        match self {
            Self::BoolVal(b) => *b,
            _ => unreachable!("expected bool flag value"),
        }
    }
}

pub(super) struct ParsedSpecTokens {
    pub(super) flags: Vec<(&'static str, RawFlagVal)>,
    pub(super) positionals: Vec<String>,
}

pub(super) fn unknown_flag_or_pos(tok: &str, cmd: &str) -> IrError {
    if tok.starts_with('-') {
        IrError::usage("unknown_flag", format!("unknown flag `{tok}` for `{cmd}`"))
    } else {
        IrError::usage(
            "unexpected_arg",
            format!("unexpected positional argument `{tok}` for `{cmd}`"),
        )
    }
}

pub(super) fn parse_with_spec(args: &[String], cmd_name: &str) -> IrResult<ParsedSpecTokens> {
    let spec: &CommandSpec = find_command_spec(cmd_name).expect("command spec must exist");
    let mut flags = Vec::new();
    let mut seen_single = BTreeSet::<&'static str>::new();
    let mut positionals = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let tok = args[i].as_str();
        let (name, inline_val) = split_flag_token(tok);
        if let Some(fs) = spec.flags.iter().find(|f| f.matches(name)) {
            if matches!(fs.arity, FlagArity::Value) && !fs.repeatable && !seen_single.insert(fs.key)
            {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!("duplicate flag `{}` for `{cmd_name}`", fs.key),
                ));
            }
            let val = match fs.arity {
                FlagArity::Bool => {
                    reject_inline_val(name, inline_val)?;
                    i += 1;
                    RawFlagVal::Present
                }
                FlagArity::Value => {
                    let v = next_val(args, &mut i, inline_val, name)?;
                    RawFlagVal::Str(v)
                }
                FlagArity::TwoTokensOrInline => {
                    if let Some(v) = inline_val {
                        i += 1;
                        RawFlagVal::Str(v.to_owned())
                    } else {
                        let first = next_val(args, &mut i, None, name)?;
                        if i >= args.len() || args[i].starts_with('-') {
                            return Err(IrError::usage(
                                "missing_flag_value",
                                format!("`{name}` expects KIND TARGET"),
                            ));
                        }
                        let second = args[i].clone();
                        i += 1;
                        RawFlagVal::Str(format!("{first} {second}"))
                    }
                }
                FlagArity::GreedyNonFlagCsv => {
                    reject_inline_val(name, inline_val)?;
                    i += 1;
                    let mut collected = Vec::new();
                    while i < args.len() && !args[i].starts_with('-') {
                        push_csv(&mut collected, &args[i]);
                        i += 1;
                    }
                    RawFlagVal::List(collected)
                }
                FlagArity::OptionalBool => {
                    let b = if let Some(v) = inline_val {
                        i += 1;
                        parse_bool_literal(v, name)?
                    } else if i + 1 < args.len() && matches!(args[i + 1].as_str(), "true" | "false")
                    {
                        let b = args[i + 1] == "true";
                        i += 2;
                        b
                    } else {
                        i += 1;
                        true
                    };
                    RawFlagVal::BoolVal(b)
                }
            };
            flags.push((fs.key, val));
        } else if !tok.starts_with('-') && spec.accepts_positionals {
            positionals.push(tok.to_owned());
            i += 1;
        } else {
            return Err(unknown_flag_or_pos(name, spec.name));
        }
    }
    Ok(ParsedSpecTokens { flags, positionals })
}

fn parse_bool_literal(raw: &str, flag: &str) -> IrResult<bool> {
    match raw {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(IrError::usage(
            "invalid_flag_value",
            format!("{flag} expects true|false, got `{raw}`"),
        )),
    }
}

pub(super) fn push_csv(dst: &mut Vec<String>, raw: &str) {
    for part in raw.split(',') {
        let t = part.trim();
        if !t.is_empty() {
            dst.push(t.to_owned());
        }
    }
}

pub(super) fn push_csv_balanced(dst: &mut Vec<String>, raw: &str) {
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in raw.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let t = raw[start..idx].trim();
                if !t.is_empty() {
                    dst.push(t.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = raw[start..].trim();
    if !tail.is_empty() {
        dst.push(tail.to_owned());
    }
}

pub(super) fn parse_bound_kv(raw: &str, flag: &str) -> IrResult<(String, i64, i64)> {
    let (key, range) = raw.split_once('=').ok_or_else(|| {
        IrError::usage("invalid_bound_arg", format!("{flag} expects KEY=MIN..MAX"))
    })?;
    let (min_s, max_s) = range
        .split_once("..")
        .ok_or_else(|| IrError::usage("invalid_bound_arg", format!("{flag} expects MIN..MAX")))?;
    let min = min_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound min `{min_s}`"),
        )
    })?;
    let max = max_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound max `{max_s}`"),
        )
    })?;
    Ok((key.to_owned(), min, max))
}
