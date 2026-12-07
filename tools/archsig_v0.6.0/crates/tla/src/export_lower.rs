//! `tla export` のフィールド・操作・不変条件を `TLA+` 表現へ下ろす補助モジュール。

use crate::export::TlaExportRequest;
use crate::expr::{ExprContext, collect_called_view_qnames, nullary_enum_variants, translate_expr};
use crate::ident::allocate_tla_ident;
use crate::render::{ActionSpec, FieldSpec, IntBound, InvariantSpec, ScalarKind};
use archsig_ir::model::{
    FieldState, IrInvariant, IrOperation, IrSnapshot, IrSubject, IrValue, UnifiedIr,
};
use archsig_ir::{IrError, IrResult};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct CollectFieldsInput<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) subject: &'a IrSubject,
    pub(crate) entity_full: &'a str,
    pub(crate) overrides: Option<&'a BTreeMap<(String, String), Option<IrValue>>>,
    pub(crate) req: &'a TlaExportRequest,
}

pub(crate) struct TranslateOpsInput<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) ops: &'a [&'a IrOperation],
    pub(crate) entity_full: &'a str,
    pub(crate) field_to_var: &'a BTreeMap<String, String>,
    pub(crate) all_vars: &'a [String],
    pub(crate) used_top_idents: &'a BTreeSet<String>,
    pub(crate) op_tla_names: &'a BTreeMap<String, String>,
    pub(crate) req: &'a TlaExportRequest,
}

pub(crate) fn collect_export_fields(
    input: CollectFieldsInput<'_>,
    used_idents: &mut BTreeSet<String>,
    bounded_var_count: &mut u64,
    assumptions: &mut Vec<String>,
) -> IrResult<(Vec<FieldSpec>, BTreeMap<String, String>)> {
    let CollectFieldsInput {
        ir,
        snap,
        subject,
        entity_full,
        overrides,
        req,
    } = input;
    for (fname, fstate) in &subject.fields {
        let ty = match fstate {
            FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
        };
        let is_nullary_enum = matches!(
            ty,
            ResolvedType::Data(dq)
                if ir
                    .object_model
                    .data_types
                    .get(dq)
                    .and_then(nullary_enum_variants)
                    .is_some()
        );
        if !matches!(ty, ResolvedType::Z | ResolvedType::Bool) && !is_nullary_enum {
            return Err(IrError::unsupported(
                "unsupported_field_type",
                format!(
                    "unsupported field `{entity_full}.{fname}`: TLA+ export supports Z, Bool, and nullary finite data enums only"
                ),
            ));
        }
    }

    let mut used_bound_keys = BTreeSet::new();
    let mut fields = Vec::new();
    let mut field_to_var = BTreeMap::new();
    for (short_name, fstate) in &subject.fields {
        let full_name = format!("{entity_full}.{short_name}");
        let ov_val = overrides.and_then(|ov| ov.get(&(subject.id.clone(), short_name.clone())));
        let eff = match ov_val {
            Some(opt) => opt.as_ref(),
            None => match fstate {
                FieldState::Known { value, .. } => Some(value),
                FieldState::Missing { .. } => None,
            },
        };
        let Some(val) = eff else {
            return Err(IrError::invalid(
                "unobserved_field",
                format!(
                    "unobserved field `{full_name}` on @{}/{}: TLA+ export never fills missing fields with defaults",
                    snap.id, subject.id
                ),
            ));
        };
        let (kind, init_tla, bound) = match val {
            IrValue::Int(n) => {
                let b = resolve_unique_bound(
                    &req.bounds,
                    short_name,
                    &full_name,
                    "--bound",
                    &mut used_bound_keys,
                )?;
                if b.min > b.max {
                    return Err(IrError::invalid(
                        "invalid_bound",
                        format!(
                            "invalid bound for `{short_name}`: min ({}) > max ({})",
                            b.min, b.max
                        ),
                    ));
                }
                let n_str = n.to_string();
                let in_range = n_str
                    .parse::<i128>()
                    .is_ok_and(|x| x >= i128::from(b.min) && x <= i128::from(b.max));
                if !in_range {
                    return Err(IrError::invalid(
                        "init_out_of_bound",
                        format!(
                            "initial value {n_str} of `{short_name}` is outside declared bound {}..{}",
                            b.min, b.max
                        ),
                    ));
                }
                *bounded_var_count += 1;
                assumptions.push(format!("state_bound:{short_name} in {}..{}", b.min, b.max));
                (ScalarKind::Z, n_str, Some(b))
            }
            IrValue::Bool(b) => {
                if req.bounds.contains_key(short_name) || req.bounds.contains_key(&full_name) {
                    return Err(IrError::invalid(
                        "invalid_bound",
                        format!(
                            "--bound cannot be specified for Bool field `{short_name}` (BOOLEAN domain is finite)"
                        ),
                    ));
                }
                let lit = if *b { "TRUE" } else { "FALSE" }.to_owned();
                (ScalarKind::Bool, lit, None)
            }
            IrValue::Ctor { path, args } if args.is_empty() => {
                let fty = match fstate {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
                };
                let ResolvedType::Data(dq) = fty else {
                    return Err(IrError::unsupported(
                        "unsupported_field_value",
                        format!("unexpected constructor value on `{full_name}`"),
                    ));
                };
                let Some(variants) = ir
                    .object_model
                    .data_types
                    .get(dq)
                    .and_then(nullary_enum_variants)
                else {
                    return Err(IrError::unsupported(
                        "unsupported_field_type",
                        format!("non-nullary data type `{dq}` is unsupported in TLA+ export"),
                    ));
                };
                if req.bounds.contains_key(short_name) || req.bounds.contains_key(&full_name) {
                    return Err(IrError::invalid(
                        "invalid_bound",
                        format!(
                            "--bound cannot be specified for finite enum field `{short_name}`"
                        ),
                    ));
                }
                let ctor_short = path.rsplit('.').next().unwrap_or(path);
                if !variants.iter().any(|v| v == ctor_short) {
                    return Err(IrError::invalid(
                        "invalid_enum_value",
                        format!("constructor `{path}` does not belong to `{dq}`"),
                    ));
                }
                (
                    ScalarKind::DataEnum {
                        qname: dq.clone(),
                        variants,
                    },
                    format!("\"{ctor_short}\""),
                    None,
                )
            }
            _ => {
                return Err(IrError::unsupported(
                    "unsupported_field_value",
                    format!("mismatched value kind on `{full_name}`"),
                ));
            }
        };
        let tla_var = allocate_tla_ident(short_name, "v_", used_idents);
        field_to_var.insert(short_name.clone(), tla_var.clone());
        fields.push(FieldSpec {
            archsig_field: full_name,
            short_field: short_name.clone(),
            tla_var,
            ty: kind,
            init_tla,
            bound,
        });
    }

    if let Some(unused) = req
        .bounds
        .keys()
        .find(|k| !used_bound_keys.contains(k.as_str()))
    {
        return Err(IrError::invalid(
            "unused_bound",
            format!("unused --bound key `{unused}` does not match any Z field of `{entity_full}`"),
        ));
    }
    if fields.is_empty() {
        return Err(IrError::invalid(
            "empty_entity_fields",
            format!("entity `{entity_full}` has no state fields to export"),
        ));
    }
    Ok((fields, field_to_var))
}

pub(crate) fn translate_operations(
    input: TranslateOpsInput<'_>,
    bounded_var_count: &mut u64,
    assumptions: &mut Vec<String>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<Vec<ActionSpec>> {
    let TranslateOpsInput {
        ir,
        ops,
        entity_full,
        field_to_var,
        all_vars,
        used_top_idents,
        op_tla_names,
        req,
    } = input;
    let mut actions = Vec::with_capacity(ops.len());
    let mut used_param_keys = BTreeSet::new();
    for op in ops {
        let Some((entity_param, first_ty)) = op.params.first() else {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` has no entity parameter", op.qname),
            ));
        };
        if !matches!(first_ty, ResolvedType::Entity(e) if e == entity_full) {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` targets a different entity", op.qname),
            ));
        }
        let mut act_idents = used_top_idents.clone();
        let mut extra_param_to_tla = BTreeMap::new();
        let mut quant_binders = Vec::new();
        for (pname, pty) in op.params.iter().skip(1) {
            let tla_param = allocate_tla_ident(pname, "p_", &mut act_idents);
            extra_param_to_tla.insert(pname.clone(), tla_param.clone());
            let key = format!("{}.{pname}", op.name);
            match pty {
                ResolvedType::Bool => {
                    if req.param_bounds.contains_key(&key) {
                        return Err(IrError::invalid(
                            "invalid_param_bound",
                            format!("--param cannot be specified for Bool parameter `{key}`"),
                        ));
                    }
                    quant_binders.push(format!("{tla_param} \\in BOOLEAN"));
                }
                ResolvedType::Z => {
                    let b = req.param_bounds.get(&key).copied().ok_or_else(|| {
                        IrError::invalid(
                            "missing_param_bound",
                            format!(
                                "missing explicit bound for `{key}`: pass --param {key}=MIN..MAX"
                            ),
                        )
                    })?;
                    used_param_keys.insert(key.clone());
                    if b.min > b.max {
                        return Err(IrError::invalid(
                            "invalid_param_bound",
                            format!(
                                "invalid param bound for `{key}`: min ({}) > max ({})",
                                b.min, b.max
                            ),
                        ));
                    }
                    *bounded_var_count += 1;
                    assumptions.push(format!("param_domain:{key} in {}..{}", b.min, b.max));
                    quant_binders.push(format!("{tla_param} \\in {}..{}", b.min, b.max));
                }
                ResolvedType::Data(dq) => {
                    let Some(variants) = ir
                        .object_model
                        .data_types
                        .get(dq)
                        .and_then(nullary_enum_variants)
                    else {
                        return Err(IrError::unsupported(
                            "unsupported_param_type",
                            format!(
                                "unsupported parameter `{pname}` type `{dq}` on `{}`",
                                op.qname
                            ),
                        ));
                    };
                    if req.param_bounds.contains_key(&key) {
                        return Err(IrError::invalid(
                            "invalid_param_bound",
                            format!(
                                "--param cannot be specified for finite enum parameter `{key}`"
                            ),
                        ));
                    }
                    let quoted: Vec<String> = variants.iter().map(|v| format!("\"{v}\"")).collect();
                    quant_binders.push(format!("{tla_param} \\in {{{}}}", quoted.join(", ")));
                }
                other => {
                    return Err(IrError::unsupported(
                        "unsupported_param_type",
                        format!(
                            "unsupported parameter `{pname}` type `{other:?}` on `{}`",
                            op.qname
                        ),
                    ));
                }
            }
        }
        let ctx = ExprContext {
            decl_name: &op.qname,
            entity_param,
            field_to_var,
            extra_param_to_tla: &extra_param_to_tla,
            law_module: &op.module,
            views: &ir.visibility_cover.views,
            data_types: &ir.object_model.data_types,
        };
        let mut conjuncts = Vec::new();
        if let Some(g) = &op.when_expr {
            collect_called_view_qnames(g, &op.module, &ir.visibility_cover.views, used_views);
            conjuncts.push(
                translate_expr(&ctx, g)
                    .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?,
            );
        }
        let mut updated_vars = BTreeSet::new();
        for pa in &op.post_assigns {
            if &pa.target != entity_param {
                return Err(IrError::unsupported(
                    "unsupported_post_assign",
                    format!(
                        "operation `{}` updates non-target `{}.{}`",
                        op.qname, pa.target, pa.field
                    ),
                ));
            }
            let Some(tla_var) = field_to_var.get(&pa.field) else {
                return Err(IrError::unsupported(
                    "unsupported_post_assign",
                    format!(
                        "operation `{}` updates unknown or non-scalar field `{}`",
                        op.qname, pa.field
                    ),
                ));
            };
            if !updated_vars.insert(tla_var.clone()) {
                return Err(IrError::invalid(
                    "duplicate_post_assign",
                    format!(
                        "operation `{}` updates field `{}` more than once",
                        op.qname, pa.field
                    ),
                ));
            }
            collect_called_view_qnames(
                &pa.value,
                &op.module,
                &ir.visibility_cover.views,
                used_views,
            );
            let rhs_tla = translate_expr(&ctx, &pa.value)
                .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?;
            conjuncts.push(format!("{tla_var}' = {rhs_tla}"));
        }
        let unchanged: Vec<&str> = all_vars
            .iter()
            .filter(|v| !updated_vars.contains(*v))
            .map(String::as_str)
            .collect();
        if !unchanged.is_empty() {
            conjuncts.push(format!("UNCHANGED <<{}>>", unchanged.join(", ")));
        }
        let core = conjuncts
            .iter()
            .map(|c| format!("  /\\ {c}"))
            .collect::<Vec<_>>()
            .join("\n");
        let tla_body = if quant_binders.is_empty() {
            core
        } else {
            format!("  \\E {} :\n{core}", quant_binders.join(", "))
        };
        let tla_action = op_tla_names
            .get(&op.qname)
            .cloned()
            .unwrap_or_else(|| format!("Action_{}", op.name));
        actions.push(ActionSpec {
            archsig_operation: op.qname.clone(),
            short_name: op.name.clone(),
            tla_action,
            tla_body,
        });
    }

    if let Some(unused) = req
        .param_bounds
        .keys()
        .find(|k| !used_param_keys.contains(k.as_str()))
    {
        return Err(IrError::invalid(
            "unused_param_bound",
            format!(
                "unused --param key `{unused}` does not match any Z parameter of `{}`",
                req.law_module
            ),
        ));
    }
    Ok(actions)
}

pub(crate) fn translate_invariants(
    ir: &UnifiedIr,
    req_invs: &[&IrInvariant],
    entity_full: &str,
    field_to_var: &BTreeMap<String, String>,
    inv_tla_names: &BTreeMap<String, String>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<Vec<InvariantSpec>> {
    let mut out = Vec::with_capacity(req_invs.len());
    let empty_extra = BTreeMap::new();
    for inv in req_invs {
        let Some((ep, ResolvedType::Entity(ent))) = inv.entity_params.first() else {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                "invariant missing entity param",
            ));
        };
        if ent != entity_full {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                "invariant entity mismatch",
            ));
        }
        let ctx = ExprContext {
            decl_name: &inv.qname,
            entity_param: ep,
            field_to_var,
            extra_param_to_tla: &empty_extra,
            law_module: &inv.module,
            views: &ir.visibility_cover.views,
            data_types: &ir.object_model.data_types,
        };
        collect_called_view_qnames(
            &inv.body,
            &inv.module,
            &ir.visibility_cover.views,
            used_views,
        );
        let body_tla = translate_expr(&ctx, &inv.body)
            .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?;
        let full_tla = if let Some(g) = &inv.when_expr {
            collect_called_view_qnames(g, &inv.module, &ir.visibility_cover.views, used_views);
            let g_tla = translate_expr(&ctx, g)
                .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?;
            format!("({g_tla} => {body_tla})")
        } else {
            body_tla
        };
        let tla_invariant = inv_tla_names
            .get(&inv.qname)
            .cloned()
            .unwrap_or_else(|| format!("Inv_{}", inv.name));
        out.push(InvariantSpec {
            archsig_invariant: inv.qname.clone(),
            short_name: inv.name.clone(),
            tla_invariant,
            tla_body: full_tla,
        });
    }
    Ok(out)
}

fn resolve_unique_bound(
    map: &BTreeMap<String, IntBound>,
    primary: &str,
    secondary: &str,
    flag_name: &str,
    used_keys: &mut BTreeSet<String>,
) -> IrResult<IntBound> {
    let first = map.get(primary).copied();
    let second = if secondary != primary {
        map.get(secondary).copied()
    } else {
        None
    };
    match (first, second) {
        (Some(_), Some(_)) => Err(IrError::invalid(
            "conflicting_bound",
            format!("conflicting {flag_name} entries for `{primary}` and `{secondary}`"),
        )),
        (Some(b), None) => {
            used_keys.insert(primary.to_owned());
            Ok(b)
        }
        (None, Some(b)) => {
            used_keys.insert(secondary.to_owned());
            Ok(b)
        }
        (None, None) => Err(IrError::invalid(
            "missing_bound",
            format!(
                "missing explicit finite bound for `{primary}`: pass {flag_name} {primary}=MIN..MAX"
            ),
        )),
    }
}
