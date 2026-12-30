//! `IrValue` ↔ `TypedExpr` 相互変換と `TypedPattern` 照合の共通 fail-closed ヘルパ。
//!
//! `verify/safe_scheme_control_specialize.rs` と `solve/coalgebra_specialize.rs` の
//! 二重実装と型不一致時のサイレントフォールバックを防ぐ単一実装。

use archsig_ir::model::IrValue;
use archsig_ir::{IrRat, TypedExpr, TypedExprKind, TypedPattern, TypedPatternKind, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::BTreeMap;

/// コンストラクタパス（完全修飾名または末尾一致短縮名）の一致判定。
pub(crate) fn ctor_paths_match(a: &str, b: &str) -> bool {
    a == b
        || a.strip_suffix(b).is_some_and(|p| p.ends_with('.'))
        || b.strip_suffix(a).is_some_and(|p| p.ends_with('.'))
}

/// リテラル `TypedExpr` を `IrValue` へ変換する（非リテラル式は `None`）。
pub(crate) fn typed_expr_to_ir_value(expr: &TypedExpr) -> Option<IrValue> {
    match &expr.kind {
        TypedExprKind::Unit => Some(IrValue::Unit),
        TypedExprKind::Bool(b) => Some(IrValue::Bool(*b)),
        TypedExprKind::String(s) => Some(IrValue::Str(s.clone())),
        TypedExprKind::Int(n) => Some(IrValue::Int(n.clone())),
        TypedExprKind::Rat { num, den } => {
            IrRat::try_new(num.clone(), den.clone()).map(IrValue::Rat)
        }
        TypedExprKind::Fp { value, modulus } => {
            if modulus.is_zero() {
                return None;
            }
            let norm = value.mod_floor(&BigInt::from(modulus.clone()));
            Some(IrValue::Fp {
                value: norm,
                modulus: modulus.clone(),
            })
        }
        TypedExprKind::None => Some(IrValue::None),
        TypedExprKind::Some(inner) => {
            typed_expr_to_ir_value(inner).map(|v| IrValue::Some(Box::new(v)))
        }
        TypedExprKind::Tuple(items) => items
            .iter()
            .map(typed_expr_to_ir_value)
            .collect::<Option<Vec<_>>>()
            .map(IrValue::Tuple),
        TypedExprKind::Ctor {
            ctor_qname, args, ..
        } => args
            .iter()
            .map(typed_expr_to_ir_value)
            .collect::<Option<Vec<_>>>()
            .map(|av| IrValue::Ctor {
                path: ctor_qname.clone(),
                args: av,
            }),
        _ => None,
    }
}

/// `IrValue` を期待型 `ty` に従って fail-closed で `TypedExpr` へ変換する。
/// 型不一致・未知コンストラクタ・非対応値（`SubjectRef` / `Seq` / `Map` 等）は `None` を返す。
pub(crate) fn ir_value_to_typed_expr(
    ir: &UnifiedIr,
    val: &IrValue,
    ty: &ResolvedType,
) -> Option<TypedExpr> {
    let kind = match (val, ty) {
        (IrValue::Unit, ResolvedType::Unit) => TypedExprKind::Unit,
        (IrValue::Bool(b), ResolvedType::Bool) => TypedExprKind::Bool(*b),
        (IrValue::Str(s), ResolvedType::Text) => TypedExprKind::String(s.clone()),
        (IrValue::Int(n), ResolvedType::Z) => TypedExprKind::Int(n.clone()),
        (IrValue::Rat(r), ResolvedType::Q) => TypedExprKind::Rat {
            num: r.num().clone(),
            den: r.den().clone(),
        },
        (IrValue::Fp { value, modulus }, ResolvedType::Fp(expected_mod))
            if modulus == expected_mod && !modulus.is_zero() =>
        {
            TypedExprKind::Fp {
                value: value.clone(),
                modulus: modulus.clone(),
            }
        }
        (IrValue::None, ResolvedType::Option(_)) => TypedExprKind::None,
        (IrValue::Some(inner), ResolvedType::Option(inner_ty)) => {
            let te = ir_value_to_typed_expr(ir, inner, inner_ty)?;
            TypedExprKind::Some(Box::new(te))
        }
        (IrValue::Tuple(vs), ResolvedType::Tuple(ts)) if vs.len() == ts.len() => {
            let items = vs
                .iter()
                .zip(ts.iter())
                .map(|(v, t)| ir_value_to_typed_expr(ir, v, t))
                .collect::<Option<Vec<_>>>()?;
            TypedExprKind::Tuple(items)
        }
        (IrValue::Ctor { path, args }, ResolvedType::Data(dq)) => {
            let dt = ir.object_model.data_types.get(dq)?;
            let ctor = dt
                .ctors
                .iter()
                .find(|c| ctor_paths_match(&c.qname, path) && c.args.len() == args.len())?;
            let targs = args
                .iter()
                .zip(ctor.args.iter())
                .map(|(a, aty)| ir_value_to_typed_expr(ir, a, aty))
                .collect::<Option<Vec<_>>>()?;
            TypedExprKind::Ctor {
                data_qname: dq.clone(),
                ctor_qname: ctor.qname.clone(),
                ctor_short: ctor.name.clone(),
                args: targs,
            }
        }
        _ => return None,
    };
    Some(TypedExpr {
        kind,
        ty: ty.clone(),
    })
}

/// `TypedPattern` と `IrValue` を照合し、成功時は束縛マップを返す。
/// `strict_ctor_qname = true` のときは完全修飾名一致のみ、`false` のときは短縮名一致も許容する。
pub(crate) fn match_typed_pattern(
    pat: &TypedPattern,
    val: &IrValue,
    strict_ctor_qname: bool,
) -> Option<BTreeMap<String, IrValue>> {
    let mut bindings = BTreeMap::new();
    if match_typed_pattern_into(pat, val, strict_ctor_qname, &mut bindings) {
        Some(bindings)
    } else {
        None
    }
}

fn match_typed_pattern_into(
    pat: &TypedPattern,
    val: &IrValue,
    strict_ctor_qname: bool,
    out: &mut BTreeMap<String, IrValue>,
) -> bool {
    match (&pat.kind, val) {
        (TypedPatternKind::Wildcard, _) => true,
        (TypedPatternKind::Unit, IrValue::Unit) => true,
        (TypedPatternKind::Bool(a), IrValue::Bool(b)) => a == b,
        (TypedPatternKind::String(a), IrValue::Str(b)) => a == b,
        (TypedPatternKind::Int(a), IrValue::Int(b)) => a == b,
        (TypedPatternKind::Rat { num, den }, IrValue::Rat(r)) => {
            IrRat::try_new(num.clone(), den.clone()).is_some_and(|lit| lit == *r)
        }
        (
            TypedPatternKind::Fp { value, modulus },
            IrValue::Fp {
                value: vv,
                modulus: vm,
            },
        ) => {
            !modulus.is_zero() && modulus == vm && {
                let m = BigInt::from(modulus.clone());
                value.mod_floor(&m) == vv.mod_floor(&m)
            }
        }
        (TypedPatternKind::None, IrValue::None) => true,
        (TypedPatternKind::Some(ip), IrValue::Some(iv)) => {
            match_typed_pattern_into(ip, iv, strict_ctor_qname, out)
        }
        (TypedPatternKind::Tuple(ps), IrValue::Tuple(vs)) if ps.len() == vs.len() => ps
            .iter()
            .zip(vs)
            .all(|(p, v)| match_typed_pattern_into(p, v, strict_ctor_qname, out)),
        (
            TypedPatternKind::Ctor {
                ctor_qname, args, ..
            },
            IrValue::Ctor { path, args: vargs },
        ) if args.len() == vargs.len()
            && if strict_ctor_qname {
                path == ctor_qname
            } else {
                ctor_paths_match(ctor_qname, path)
            } =>
        {
            args.iter()
                .zip(vargs)
                .all(|(p, v)| match_typed_pattern_into(p, v, strict_ctor_qname, out))
        }
        (TypedPatternKind::Var(name), v) => {
            out.insert(name.clone(), v.clone());
            true
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_ir::{TypedPattern, TypedPatternKind};
    use num_bigint::BigUint;

    #[test]
    fn ir_value_to_typed_expr_fails_closed_on_type_mismatch_and_unsupported() {
        use archsig_lang::check::check_bundle;
        use archsig_lang::parser::{
            archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
            workspace::parse_workspace_file,
        };
        use archsig_lang::span::SourceFile;

        let f0 = SourceFile::new(
            0,
            "archsig.workspace".to_owned(),
            "workspace T { root \".\"; schemas [\"a.atoms\"]; laws [\"a.law\"]; maps [\"a.archmap\"]; }\n".to_owned(),
        );
        let f1 = SourceFile::new(
            1,
            "a.atoms".to_owned(),
            "schema S version 1 { entity E \"e\" { a: Z \"a\"; } }\n".to_owned(),
        );
        let f2 = SourceFile::new(
            2,
            "a.law".to_owned(),
            "law L using S { invariant required ok(x: E) { x.a == 0 } }\n".to_owned(),
        );
        let f3 = SourceFile::new(
            3,
            "a.archmap".to_owned(),
            "archmap M using S { origin o1 observed via static_analysis @ \"a.rs:1\"; snapshot s1 by o1 { subject e1: E { a = 0; } } }\n".to_owned(),
        );
        let bundle = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&bundle, None).unwrap();
        // Primitive, None, and Fp modulus mismatches must fail closed (None).
        assert!(ir_value_to_typed_expr(&ir, &IrValue::Bool(true), &ResolvedType::Z).is_none());
        assert!(ir_value_to_typed_expr(&ir, &IrValue::None, &ResolvedType::Bool).is_none());
        assert!(
            ir_value_to_typed_expr(
                &ir,
                &IrValue::Fp {
                    value: BigInt::from(2),
                    modulus: BigUint::from(5u32),
                },
                &ResolvedType::Fp(BigUint::from(7u32))
            )
            .is_none()
        );
        assert!(
            ir_value_to_typed_expr(
                &ir,
                &IrValue::Some(Box::new(IrValue::Bool(true))),
                &ResolvedType::Bool
            )
            .is_none()
        );
        assert!(
            ir_value_to_typed_expr(
                &ir,
                &IrValue::SubjectRef {
                    snapshot: "s1".to_owned(),
                    subject: "x1".to_owned(),
                },
                &ResolvedType::Unit
            )
            .is_none()
        );
    }

    #[test]
    fn match_typed_pattern_supports_string_int_rat_fp_literals_and_guards_zero_modulus() {
        let p_str = TypedPattern {
            kind: TypedPatternKind::String("ok".to_owned()),
            ty: ResolvedType::Text,
        };
        assert!(match_typed_pattern(&p_str, &IrValue::Str("ok".to_owned()), false).is_some());
        assert!(match_typed_pattern(&p_str, &IrValue::Str("no".to_owned()), false).is_none());

        let p_int = TypedPattern {
            kind: TypedPatternKind::Int(BigInt::from(42)),
            ty: ResolvedType::Z,
        };
        assert!(match_typed_pattern(&p_int, &IrValue::Int(BigInt::from(42)), false).is_some());
        assert!(match_typed_pattern(&p_int, &IrValue::Int(BigInt::from(7)), false).is_none());

        let p_rat = TypedPattern {
            kind: TypedPatternKind::Rat {
                num: BigInt::from(2),
                den: BigInt::from(4),
            },
            ty: ResolvedType::Q,
        };
        let half = IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap();
        assert!(match_typed_pattern(&p_rat, &IrValue::Rat(half), false).is_some());

        let p_fp = TypedPattern {
            kind: TypedPatternKind::Fp {
                value: BigInt::from(8),
                modulus: BigUint::from(5u32),
            },
            ty: ResolvedType::Fp(BigUint::from(5u32)),
        };
        let fp3 = IrValue::Fp {
            value: BigInt::from(3),
            modulus: BigUint::from(5u32),
        };
        assert!(match_typed_pattern(&p_fp, &fp3, false).is_some());

        // Zero modulus must return None instead of panicking on mod_floor(0).
        let p_fp0 = TypedPattern {
            kind: TypedPatternKind::Fp {
                value: BigInt::from(0),
                modulus: BigUint::from(0u32),
            },
            ty: ResolvedType::Fp(BigUint::from(0u32)),
        };
        let fp0 = IrValue::Fp {
            value: BigInt::from(0),
            modulus: BigUint::from(0u32),
        };
        assert!(match_typed_pattern(&p_fp0, &fp0, false).is_none());

        let expr_fp0 = TypedExpr {
            kind: TypedExprKind::Fp {
                value: BigInt::from(0),
                modulus: BigUint::from(0u32),
            },
            ty: ResolvedType::Fp(BigUint::from(0u32)),
        };
        assert!(typed_expr_to_ir_value(&expr_fp0).is_none());
    }
}
