//! 有限型・エンティティ型の値集合列挙（`max_enum_points` / `max_fp_points` 境界保護付き）。

use crate::error::{EvalError, EvalResult};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{IrValue, UndeterminedCode, UnifiedIr, format_resolved_type};
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use std::collections::BTreeSet;

const MAX_DOMAIN_ENUM_DEPTH: usize = 32;

pub(crate) fn check_bound_subject_type(
    pname: &str,
    bsnap: &str,
    bsubj: &str,
    actual_type: &str,
    expected_ty: &ResolvedType,
) -> EvalResult<()> {
    let expected_q = match expected_ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::usage(format!(
                "`--bind {pname}=@{bsnap}/{bsubj}` expected entity/arrow parameter, found `{}`",
                format_resolved_type(other)
            )));
        }
    };
    if actual_type != expected_q {
        return Err(EvalError::usage(format!(
            "`--bind {pname}=@{bsnap}/{bsubj}` has type `{actual_type}`, expected `{expected_q}`"
        )));
    }
    Ok(())
}

pub(crate) fn matching_subjects_filtered(
    snap: &archsig_ir::IrSnapshot,
    ty: &ResolvedType,
    snap_id: &str,
    excluded: Option<&BTreeSet<String>>,
) -> EvalResult<Vec<IrValue>> {
    let target_q = match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::invalid(format!(
                "expected entity/arrow parameter type, got `{}`",
                format_resolved_type(other)
            )));
        }
    };
    let Some(ids) = snap.subjects_by_type.get(target_q) else {
        return Ok(Vec::new());
    };
    Ok(ids
        .iter()
        .filter(|id| !excluded.is_some_and(|ex| ex.contains(*id)))
        .map(|id| IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: id.clone(),
        })
        .collect())
}

/// 有限型・エンティティ型の値集合を列挙する（量化式 `QuantDomain::Type` 用）。
pub fn enumerate_domain_values(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
) -> EvalResult<Vec<IrValue>> {
    enumerate_domain_values_filtered(ir, snapshot_id, ty, control, None)
}

/// 除外 subject 集合を適用して有限型・エンティティ型の値集合を列挙する。
pub fn enumerate_domain_values_filtered(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
    excluded: Option<&BTreeSet<String>>,
) -> EvalResult<Vec<IrValue>> {
    enumerate_domain_values_depth(ir, snapshot_id, ty, control, excluded, 0)
}

/// 有限リスト列の直積を `max_pts` 上限と中断チェック付きで構築する。
pub fn bounded_cartesian_product(
    lists: &[Vec<IrValue>],
    max_pts: usize,
    ctx_label: &str,
    control: Option<&Control>,
) -> EvalResult<Vec<Vec<IrValue>>> {
    bounded_product(lists, max_pts, 0, ctx_label, control)
}

fn bounded_product(
    lists: &[Vec<IrValue>],
    max_pts: usize,
    existing_len: usize,
    ctx_label: &str,
    control: Option<&Control>,
) -> EvalResult<Vec<Vec<IrValue>>> {
    let mut acc: Vec<Vec<IrValue>> = vec![Vec::new()];
    for list in lists {
        if list.is_empty() {
            return Ok(Vec::new());
        }
        let next_cap = acc.len().saturating_mul(list.len());
        if existing_len.saturating_add(next_cap) > max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    existing_len.saturating_add(next_cap) as u64,
                ),
                format!(
                    "{ctx_label} enumeration {} exceeds max_enum_points={max_pts}",
                    existing_len.saturating_add(next_cap)
                ),
            ));
        }
        let mut next = Vec::with_capacity(next_cap);
        for prefix in &acc {
            if let Some(ctl) = control {
                ctl.checkpoint(Checkpoint::FiniteIteration)
                    .map_err(|s| EvalError::interrupted(s, "domain enumeration cancelled"))?;
            }
            for item in list {
                let mut row = prefix.clone();
                row.push(item.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc)
}

fn enumerate_domain_values_depth(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
    excluded: Option<&BTreeSet<String>>,
    depth: usize,
) -> EvalResult<Vec<IrValue>> {
    if depth >= MAX_DOMAIN_ENUM_DEPTH {
        return Err(EvalError::undetermined(
            UndeterminedCode::FiniteEnumerationOutOfScope,
            "type nesting depth exceeds finite enumeration limit",
        ));
    }
    if let Some(ctl) = control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "domain enumeration cancelled"))?;
    }
    let max_pts = ir.limits.max_enum_points;
    match ty {
        ResolvedType::Unit => {
            if max_pts == 0 {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new("max_enum_points", 0, 1),
                    "Unit enumeration 1 exceeds max_enum_points=0",
                ));
            }
            Ok(vec![IrValue::Unit])
        }
        ResolvedType::Bool => {
            if 2 > max_pts {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new("max_enum_points", max_pts as u64, 2),
                    format!("Bool enumeration 2 exceeds max_enum_points={max_pts}"),
                ));
            }
            Ok(vec![IrValue::Bool(false), IrValue::Bool(true)])
        }
        ResolvedType::Fp(p) => {
            let p_usize = usize::try_from(p).unwrap_or(usize::MAX);
            if p_usize > ir.limits.max_fp_points {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(
                        "max_fp_points",
                        ir.limits.max_fp_points as u64,
                        p_usize as u64,
                    ),
                    format!("Fp({p}) exceeds max_fp_points={}", ir.limits.max_fp_points),
                ));
            }
            if p_usize > max_pts {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        p_usize as u64,
                    ),
                    format!("Fp({p}) exceeds max_enum_points={max_pts}"),
                ));
            }
            Ok((0..p_usize)
                .map(|v| IrValue::Fp {
                    value: BigInt::from(v),
                    modulus: p.clone(),
                })
                .collect())
        }
        ResolvedType::Data(dq) => {
            let dt = ir
                .object_model
                .data_types
                .get(dq)
                .ok_or_else(|| EvalError::usage(format!("unknown data type `{dq}`")))?;
            if !dt.is_finite {
                return Err(EvalError::undetermined(
                    UndeterminedCode::FiniteEnumerationOutOfScope,
                    format!("data type `{dq}` is not finite"),
                ));
            }
            let mut out = Vec::new();
            for c in &dt.ctors {
                if c.args.is_empty() {
                    if out.len() + 1 > max_pts {
                        return Err(EvalError::resource_limit(
                            archsig_ir::ResourceLimitInfo::new(
                                "max_enum_points",
                                max_pts as u64,
                                (out.len() + 1) as u64,
                            ),
                            format!(
                                "data `{dq}` enumeration {} exceeds max_enum_points={max_pts}",
                                out.len() + 1
                            ),
                        ));
                    }
                    out.push(IrValue::Ctor {
                        path: c.qname.clone(),
                        args: Vec::new(),
                    });
                } else {
                    let arg_vecs: Vec<Vec<IrValue>> = c
                        .args
                        .iter()
                        .map(|a| {
                            enumerate_domain_values_depth(
                                ir,
                                snapshot_id,
                                a,
                                control,
                                excluded,
                                depth + 1,
                            )
                        })
                        .collect::<EvalResult<Vec<_>>>()?;
                    let prods = bounded_product(
                        &arg_vecs,
                        max_pts,
                        out.len(),
                        &format!("data `{dq}`"),
                        control,
                    )?;
                    for prod in prods {
                        out.push(IrValue::Ctor {
                            path: c.qname.clone(),
                            args: prod,
                        });
                    }
                }
            }
            Ok(out)
        }
        ResolvedType::Option(inner) => {
            let inner_vals = enumerate_domain_values_depth(
                ir,
                snapshot_id,
                inner,
                control,
                excluded,
                depth + 1,
            )?;
            let total = 1usize.saturating_add(inner_vals.len());
            if total > max_pts {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        total as u64,
                    ),
                    format!("Option enumeration {total} exceeds max_enum_points={max_pts}"),
                ));
            }
            let mut vals = Vec::with_capacity(total);
            vals.push(IrValue::None);
            for iv in inner_vals {
                vals.push(IrValue::Some(Box::new(iv)));
            }
            Ok(vals)
        }
        ResolvedType::Tuple(ts) => {
            if ts.is_empty() {
                if max_pts == 0 {
                    return Err(EvalError::resource_limit(
                        archsig_ir::ResourceLimitInfo::new("max_enum_points", 0, 1),
                        "Tuple() enumeration 1 exceeds max_enum_points=0",
                    ));
                }
                return Ok(vec![IrValue::Tuple(Vec::new())]);
            }
            let item_vecs: Vec<Vec<IrValue>> = ts
                .iter()
                .map(|t| {
                    enumerate_domain_values_depth(ir, snapshot_id, t, control, excluded, depth + 1)
                })
                .collect::<EvalResult<Vec<_>>>()?;
            let prods = bounded_product(&item_vecs, max_pts, 0, "Tuple", control)?;
            Ok(prods.into_iter().map(IrValue::Tuple).collect())
        }
        ResolvedType::Set(inner) => {
            let elem_vals = enumerate_domain_values_depth(
                ir,
                snapshot_id,
                inner,
                control,
                excluded,
                depth + 1,
            )?;
            let n = elem_vals.len();
            let total: usize = 1usize
                .checked_shl(n as u32)
                .filter(|&t| n < usize::BITS as usize && t <= max_pts)
                .ok_or_else(|| {
                    let obs = 1u64.checked_shl(n as u32).unwrap_or(u64::MAX);
                    EvalError::resource_limit(
                        archsig_ir::ResourceLimitInfo::new("max_enum_points", max_pts as u64, obs),
                        format!(
                            "Set<{}> power-set size 2^{n} exceeds max_enum_points={max_pts}",
                            format_resolved_type(inner)
                        ),
                    )
                })?;
            let mut subsets = Vec::with_capacity(total);
            for mask in 0..total {
                if let Some(ctrl) = control
                    && let Err(sig) = ctrl.checkpoint(Checkpoint::FiniteIteration)
                {
                    return Err(EvalError::interrupted(sig, "Set power-set enumeration"));
                }
                let mut items = Vec::new();
                for (bit, ev) in elem_vals.iter().enumerate() {
                    if (mask & (1usize << bit)) != 0 {
                        items.push(ev.clone());
                    }
                }
                subsets.push(IrValue::Set(items));
            }
            Ok(subsets)
        }
        ResolvedType::Entity(_)
        | ResolvedType::Ref(_)
        | ResolvedType::Owned { .. }
        | ResolvedType::Arrow(_) => {
            let snap = &ir.object_model.snapshots[snapshot_id];
            matching_subjects_filtered(snap, ty, snapshot_id, excluded)
        }
        other => Err(EvalError::undetermined(
            UndeterminedCode::FiniteEnumerationOutOfScope,
            format!(
                "cannot finitely enumerate type `{}`",
                format_resolved_type(other)
            ),
        )),
    }
}
