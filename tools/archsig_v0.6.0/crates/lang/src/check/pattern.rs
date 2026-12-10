//! パターン型検査・重複/シャドウイング検査・網羅性/到達可能性検査（`law.md §3.2`）。

use crate::ast::expr::{MatchArm, Pattern, PatternKind};
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, span_err};
use crate::check::value_type::normalize_rat;
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{TypedPattern, TypedPatternKind};
use archsig_common::prime::is_prime;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq, Eq)]
enum ConstLitKey {
    String(String),
    Int(BigInt),
    Rat(BigInt, BigInt),
    Fp(BigInt, BigUint),
}

#[derive(Clone, Debug)]
enum Space {
    Any,
    Empty,
    Bool(bool),
    OptionNone,
    OptionSome(Box<Space>),
    Ctor { name: String, args: Vec<Space> },
    Tuple(Vec<Space>),
    Union(Vec<Space>),
    ConstLit(ConstLitKey),
}

#[allow(clippy::too_many_arguments)]
pub fn check_pattern(
    pat: &Pattern,
    expected: &ResolvedType,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    outer_vars: &HashMap<String, ResolvedType>,
    arm_vars: &mut HashMap<String, ResolvedType>,
    files: &[SourceFile],
) -> LangResult<TypedPattern> {
    check_pattern_depth(
        pat,
        expected,
        using_schemas,
        catalog,
        outer_vars,
        arm_vars,
        files,
        0,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_pattern_depth(
    pat: &Pattern,
    expected: &ResolvedType,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    outer_vars: &HashMap<String, ResolvedType>,
    arm_vars: &mut HashMap<String, ResolvedType>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<TypedPattern> {
    if depth >= crate::parser::MAX_NESTING_DEPTH {
        return Err(span_err(
            files,
            pat.span,
            "nesting_depth_exceeded",
            format!(
                "pattern nesting depth exceeds maximum allowed ({})",
                crate::parser::MAX_NESTING_DEPTH
            ),
        ));
    }
    archsig_common::maybe_grow_stack(|| {
        check_pattern_depth_inner(
            pat,
            expected,
            using_schemas,
            catalog,
            outer_vars,
            arm_vars,
            files,
            depth,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn check_pattern_depth_inner(
    pat: &Pattern,
    expected: &ResolvedType,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    outer_vars: &HashMap<String, ResolvedType>,
    arm_vars: &mut HashMap<String, ResolvedType>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<TypedPattern> {
    let wrap = |kind: TypedPatternKind| TypedPattern {
        kind,
        ty: expected.clone(),
    };
    match &pat.kind {
        PatternKind::Wildcard => Ok(wrap(TypedPatternKind::Wildcard)),
        PatternKind::Unit => {
            expect_pat_type(expected, &ResolvedType::Unit, pat.span, files)?;
            Ok(wrap(TypedPatternKind::Unit))
        }
        PatternKind::Bool(b) => {
            expect_pat_type(expected, &ResolvedType::Bool, pat.span, files)?;
            Ok(wrap(TypedPatternKind::Bool(*b)))
        }
        PatternKind::String(s) => {
            expect_pat_type(expected, &ResolvedType::Text, pat.span, files)?;
            Ok(wrap(TypedPatternKind::String(s.clone())))
        }
        PatternKind::Int(n) => match expected {
            ResolvedType::Z => Ok(wrap(TypedPatternKind::Int(n.clone()))),
            ResolvedType::Q => Ok(wrap(TypedPatternKind::Rat {
                num: n.clone(),
                den: BigInt::from(1),
            })),
            _ => Err(span_err(
                files,
                pat.span,
                "pattern_type_mismatch",
                format!("integer pattern cannot match `{}`", fmt_ty(expected)),
            )),
        },
        PatternKind::Rat { num, den } => {
            expect_pat_type(expected, &ResolvedType::Q, pat.span, files)?;
            Ok(wrap(TypedPatternKind::Rat {
                num: num.clone(),
                den: den.clone(),
            }))
        }
        PatternKind::Fp(fp) => {
            if !is_prime(&fp.modulus) {
                return Err(span_err(
                    files,
                    pat.span,
                    "non_prime_modulus",
                    format!("`Fp({})` requires a prime modulus >= 2", fp.modulus),
                ));
            }
            expect_pat_type(
                expected,
                &ResolvedType::Fp(fp.modulus.clone()),
                pat.span,
                files,
            )?;
            Ok(wrap(TypedPatternKind::Fp {
                value: fp.value.clone(),
                modulus: fp.modulus.clone(),
            }))
        }
        PatternKind::None => match expected {
            ResolvedType::Option(_) => Ok(wrap(TypedPatternKind::None)),
            _ => Err(span_err(
                files,
                pat.span,
                "pattern_type_mismatch",
                format!(
                    "`none` pattern requires `Option<T>`, found `{}`",
                    fmt_ty(expected)
                ),
            )),
        },
        PatternKind::Some(inner) => match expected {
            ResolvedType::Option(t) => {
                let typed_inner = check_pattern_depth(
                    inner,
                    t,
                    using_schemas,
                    catalog,
                    outer_vars,
                    arm_vars,
                    files,
                    depth + 1,
                )?;
                Ok(wrap(TypedPatternKind::Some(Box::new(typed_inner))))
            }
            _ => Err(span_err(
                files,
                pat.span,
                "pattern_type_mismatch",
                format!(
                    "`some(...)` pattern requires `Option<T>`, found `{}`",
                    fmt_ty(expected)
                ),
            )),
        },
        PatternKind::Tuple(items) => match expected {
            ResolvedType::Tuple(ts) if ts.len() == items.len() => {
                let mut typed_items = Vec::with_capacity(items.len());
                for (sub_p, sub_t) in items.iter().zip(ts.iter()) {
                    typed_items.push(check_pattern_depth(
                        sub_p,
                        sub_t,
                        using_schemas,
                        catalog,
                        outer_vars,
                        arm_vars,
                        files,
                        depth + 1,
                    )?);
                }
                Ok(wrap(TypedPatternKind::Tuple(typed_items)))
            }
            _ => Err(span_err(
                files,
                pat.span,
                "pattern_type_mismatch",
                format!(
                    "tuple pattern arity/type mismatch for `{}`",
                    fmt_ty(expected)
                ),
            )),
        },
        PatternKind::Ctor { path, args } => {
            let ResolvedType::Data(data_q) = expected else {
                return Err(span_err(
                    files,
                    pat.span,
                    "pattern_type_mismatch",
                    format!(
                        "constructor pattern `{}` requires `data` type, found `{}`",
                        path.joined(),
                        fmt_ty(expected)
                    ),
                ));
            };
            let data = &catalog.data_types[data_q];
            let ctor_name = resolve_ctor_short_name(path, data_q, using_schemas, pat.span, files)?;
            let Some(ctor) = data.ctors.iter().find(|c| c.name == ctor_name) else {
                return Err(span_err(
                    files,
                    pat.span,
                    "unknown_constructor",
                    format!("unknown constructor `{ctor_name}` for data `{data_q}`"),
                ));
            };
            if ctor.args.len() != args.len() {
                return Err(span_err(
                    files,
                    pat.span,
                    "constructor_arity_mismatch",
                    format!(
                        "constructor `{}` expects {} arguments, got {}",
                        ctor.qname,
                        ctor.args.len(),
                        args.len()
                    ),
                ));
            }
            let mut typed_args = Vec::with_capacity(args.len());
            for (sub_p, sub_t) in args.iter().zip(&ctor.args) {
                typed_args.push(check_pattern_depth(
                    sub_p,
                    sub_t,
                    using_schemas,
                    catalog,
                    outer_vars,
                    arm_vars,
                    files,
                    depth + 1,
                )?);
            }
            Ok(wrap(TypedPatternKind::Ctor {
                data_qname: data_q.clone(),
                ctor_qname: ctor.qname.clone(),
                ctor_short: ctor.name.clone(),
                args: typed_args,
            }))
        }
        PatternKind::Var(name) => {
            if arm_vars.contains_key(name) {
                return Err(span_err(
                    files,
                    pat.span,
                    "duplicate_pattern_var",
                    format!("duplicate pattern variable `{name}` in same match arm"),
                ));
            }
            if outer_vars.contains_key(name) {
                return Err(span_err(
                    files,
                    pat.span,
                    "variable_shadowing_forbidden",
                    format!("pattern variable `{name}` shadows an outer variable"),
                ));
            }
            arm_vars.insert(name.clone(), expected.clone());
            Ok(wrap(TypedPatternKind::Var(name.clone())))
        }
    }
}

pub fn check_match_exhaustiveness_and_reachability(
    scrutinee_ty: &ResolvedType,
    arms: &[MatchArm],
    catalog: &CheckedSchemaCatalog,
    match_span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    let mut covered = Space::Empty;
    for arm in arms {
        let arm_space = pattern_to_space(&arm.pattern, scrutinee_ty, catalog);
        let uncovered = subtract_space(&arm_space, &covered, scrutinee_ty, catalog);
        if is_empty_space(&uncovered, scrutinee_ty, catalog) {
            return Err(span_err(
                files,
                arm.span,
                "unreachable_match_arm",
                "unreachable `match` arm",
            ));
        }
        covered = Space::Union(vec![covered, arm_space]);
    }
    let remaining = subtract_space(&Space::Any, &covered, scrutinee_ty, catalog);
    if !is_empty_space(&remaining, scrutinee_ty, catalog) {
        return Err(span_err(
            files,
            match_span,
            "non_exhaustive_match",
            format!("non-exhaustive `match` on type `{}`", fmt_ty(scrutinee_ty)),
        ));
    }
    Ok(())
}

fn expect_pat_type(
    expected: &ResolvedType,
    actual: &ResolvedType,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    if expected == actual {
        Ok(())
    } else {
        Err(span_err(
            files,
            span,
            "pattern_type_mismatch",
            format!(
                "pattern expects `{}`, scrutinee has `{}`",
                fmt_ty(actual),
                fmt_ty(expected)
            ),
        ))
    }
}

pub fn resolve_ctor_short_name(
    path: &crate::ast::types::TypeRef,
    data_q: &str,
    using_schemas: &[String],
    span: Span,
    files: &[SourceFile],
) -> LangResult<String> {
    let (data_schema, data_short) = data_q.split_once('.').unwrap_or(("", data_q));
    match path.segments.as_slice() {
        [single] => Ok(single.clone()),
        [dname, cname] if dname == data_short => Ok(cname.clone()),
        [sname, dname, cname]
            if sname == data_schema && dname == data_short && using_schemas.contains(sname) =>
        {
            Ok(cname.clone())
        }
        _ => Err(span_err(
            files,
            span,
            "constructor_type_mismatch",
            format!(
                "constructor `{}` does not belong to `{data_q}`",
                path.joined()
            ),
        )),
    }
}

fn pattern_to_space(pat: &Pattern, ty: &ResolvedType, catalog: &CheckedSchemaCatalog) -> Space {
    match &pat.kind {
        PatternKind::Wildcard | PatternKind::Var(_) => Space::Any,
        PatternKind::Unit => Space::Any,
        PatternKind::Bool(b) => Space::Bool(*b),
        PatternKind::None => Space::OptionNone,
        PatternKind::Some(inner) => {
            if let ResolvedType::Option(t) = ty {
                Space::OptionSome(Box::new(pattern_to_space(inner, t, catalog)))
            } else {
                Space::Empty
            }
        }
        PatternKind::Tuple(items) => {
            if let ResolvedType::Tuple(ts) = ty {
                Space::Tuple(
                    items
                        .iter()
                        .zip(ts.iter())
                        .map(|(p, t)| pattern_to_space(p, t, catalog))
                        .collect(),
                )
            } else {
                Space::Empty
            }
        }
        PatternKind::Ctor { path, args } => {
            if let ResolvedType::Data(data_q) = ty {
                let cname = path.segments.last().cloned().unwrap_or_default();
                let data = &catalog.data_types[data_q];
                if let Some(ctor) = data.ctors.iter().find(|c| c.name == cname) {
                    let arg_spaces = args
                        .iter()
                        .zip(&ctor.args)
                        .map(|(p, t)| pattern_to_space(p, t, catalog))
                        .collect();
                    return Space::Ctor {
                        name: cname,
                        args: arg_spaces,
                    };
                }
            }
            Space::Empty
        }
        PatternKind::String(s) => Space::ConstLit(ConstLitKey::String(s.clone())),
        PatternKind::Int(n) => {
            if matches!(ty, ResolvedType::Q) {
                Space::ConstLit(ConstLitKey::Rat(n.clone(), BigInt::from(1)))
            } else {
                Space::ConstLit(ConstLitKey::Int(n.clone()))
            }
        }
        PatternKind::Rat { num, den } => {
            let (n, d) = normalize_rat(num, den);
            Space::ConstLit(ConstLitKey::Rat(n, d))
        }
        PatternKind::Fp(fp) => {
            let m = BigInt::from(fp.modulus.clone());
            Space::ConstLit(ConstLitKey::Fp(fp.value.mod_floor(&m), fp.modulus.clone()))
        }
    }
}

fn expand_any(ty: &ResolvedType, catalog: &CheckedSchemaCatalog) -> Vec<Space> {
    match ty {
        ResolvedType::Bool => vec![Space::Bool(true), Space::Bool(false)],
        ResolvedType::Option(_) => vec![Space::OptionNone, Space::OptionSome(Box::new(Space::Any))],
        ResolvedType::Data(dq) => catalog.data_types[dq]
            .ctors
            .iter()
            .map(|c| Space::Ctor {
                name: c.name.clone(),
                args: vec![Space::Any; c.args.len()],
            })
            .collect(),
        ResolvedType::Tuple(ts) => vec![Space::Tuple(vec![Space::Any; ts.len()])],
        _ => vec![Space::Any],
    }
}

fn subtract_space(
    a: &Space,
    b: &Space,
    ty: &ResolvedType,
    catalog: &CheckedSchemaCatalog,
) -> Space {
    match (a, b) {
        (Space::Empty, _) | (_, Space::Any) => Space::Empty,
        (s, Space::Empty) => s.clone(),
        (Space::Union(parts), rhs) => Space::Union(
            parts
                .iter()
                .map(|p| subtract_space(p, rhs, ty, catalog))
                .collect(),
        ),
        (s, Space::Union(parts)) => {
            let mut cur = s.clone();
            for p in parts {
                cur = subtract_space(&cur, p, ty, catalog);
                if matches!(cur, Space::Empty) {
                    break;
                }
            }
            cur
        }
        (Space::Any, rhs) => {
            let expanded = expand_any(ty, catalog);
            if expanded.len() == 1 && matches!(expanded[0], Space::Any) {
                return Space::Any;
            }
            Space::Union(
                expanded
                    .iter()
                    .map(|p| subtract_space(p, rhs, ty, catalog))
                    .collect(),
            )
        }
        (Space::ConstLit(x), Space::ConstLit(y)) => {
            if x == y {
                Space::Empty
            } else {
                Space::ConstLit(x.clone())
            }
        }
        (s, Space::ConstLit(_)) => s.clone(),
        (Space::Bool(x), Space::Bool(y)) => {
            if x == y {
                Space::Empty
            } else {
                Space::Bool(*x)
            }
        }
        (Space::OptionNone, Space::OptionNone) => Space::Empty,
        (Space::OptionNone, Space::OptionSome(_)) => Space::OptionNone,
        (Space::OptionSome(x), Space::OptionNone) => Space::OptionSome(x.clone()),
        (Space::OptionSome(x), Space::OptionSome(y)) => {
            if let ResolvedType::Option(inner) = ty {
                let diff = subtract_space(x, y, inner, catalog);
                if is_empty_space(&diff, inner, catalog) {
                    Space::Empty
                } else {
                    Space::OptionSome(Box::new(diff))
                }
            } else {
                Space::Empty
            }
        }
        (Space::Ctor { name: n1, args: a1 }, Space::Ctor { name: n2, args: a2 }) => {
            if n1 != n2 {
                return a.clone();
            }
            let ResolvedType::Data(dq) = ty else {
                return Space::Empty;
            };
            let Some(ctor) = catalog.data_types[dq].ctors.iter().find(|c| &c.name == n1) else {
                return Space::Empty;
            };
            if a1.is_empty() && a2.is_empty() {
                return Space::Empty;
            }
            let mut remnants = Vec::new();
            for i in 0..a1.len() {
                let diff = subtract_space(&a1[i], &a2[i], &ctor.args[i], catalog);
                if !is_empty_space(&diff, &ctor.args[i], catalog) {
                    let mut new_args = a1.clone();
                    new_args[i] = diff;
                    remnants.push(Space::Ctor {
                        name: n1.clone(),
                        args: new_args,
                    });
                }
            }
            if remnants.is_empty() {
                Space::Empty
            } else {
                Space::Union(remnants)
            }
        }
        (Space::Tuple(t1), Space::Tuple(t2)) => {
            let ResolvedType::Tuple(ts) = ty else {
                return Space::Empty;
            };
            let mut remnants = Vec::new();
            for i in 0..t1.len() {
                let diff = subtract_space(&t1[i], &t2[i], &ts[i], catalog);
                if !is_empty_space(&diff, &ts[i], catalog) {
                    let mut new_t = t1.clone();
                    new_t[i] = diff;
                    remnants.push(Space::Tuple(new_t));
                }
            }
            if remnants.is_empty() {
                Space::Empty
            } else {
                Space::Union(remnants)
            }
        }
        _ => a.clone(),
    }
}

fn is_empty_space(s: &Space, ty: &ResolvedType, catalog: &CheckedSchemaCatalog) -> bool {
    match s {
        Space::Empty => true,
        Space::Union(parts) => parts.iter().all(|p| is_empty_space(p, ty, catalog)),
        Space::OptionSome(inner) => {
            if let ResolvedType::Option(t) = ty {
                is_empty_space(inner, t, catalog)
            } else {
                false
            }
        }
        Space::Tuple(items) => {
            if let ResolvedType::Tuple(ts) = ty {
                items
                    .iter()
                    .zip(ts.iter())
                    .any(|(p, t)| is_empty_space(p, t, catalog))
            } else {
                false
            }
        }
        Space::Ctor { name, args } => {
            if let ResolvedType::Data(dq) = ty
                && let Some(ctor) = catalog.data_types[dq]
                    .ctors
                    .iter()
                    .find(|c| &c.name == name)
            {
                args.iter()
                    .zip(&ctor.args)
                    .any(|(p, t)| is_empty_space(p, t, catalog))
            } else {
                false
            }
        }
        _ => false,
    }
}

#[cfg(test)]
mod depth_tests {
    use super::*;
    use crate::error::LangExitKind;
    use crate::parser::schema::parse_schema_file;

    #[test]
    fn synthetic_deep_check_pattern_rejects_with_span() {
        let sf = SourceFile::new(
            0,
            "synthetic.law",
            "schema S version 1 { entity E \"e\" { x: Bool \"x\"; } }".to_owned(),
        );
        let sch = parse_schema_file(&sf).unwrap();
        let files = vec![sf];
        let catalog = crate::check::schema::check_schema_files(&[sch], &files).unwrap();
        let sp = Span::new(0, 0, 1);
        let mut pat = Pattern {
            kind: PatternKind::None,
            span: sp,
        };
        let mut rty = ResolvedType::Option(Box::new(ResolvedType::Bool));
        for _ in 0..200 {
            pat = Pattern {
                kind: PatternKind::Some(Box::new(pat)),
                span: sp,
            };
            rty = ResolvedType::Option(Box::new(rty));
        }
        let using_schemas = vec!["S".to_owned()];
        let outer = HashMap::new();
        let mut arm_vars = HashMap::new();
        let err = check_pattern(
            &pat,
            &rty,
            &using_schemas,
            &catalog,
            &outer,
            &mut arm_vars,
            &files,
        )
        .unwrap_err();
        assert_eq!(err.code, "nesting_depth_exceeded");
        assert_eq!(err.exit, LangExitKind::Invalid);
        assert!(err.span.is_some());
        assert!(err.line.is_some());
        assert!(err.col.is_some());
    }
}
