//! `tla export` のフィールド・操作・不変条件・状態制約・活性性質を `TLA+` 表現へ下ろす補助モジュール。

use crate::export::TlaExportRequest;
use crate::expr::{
    ExprContext, collect_called_view_qnames, is_supported_base_scalar, is_supported_tla_value_type,
    nullary_enum_variants, translate_expr_with_idents,
};
use crate::ident::allocate_tla_ident;
use crate::render::{
    ActionSpec, FieldSpec, IntBound, InvariantSpec, PropertySpec, ScalarKind, StateConstraintSpec,
};
use archsig_ir::model::{
    FieldState, IrInvariant, IrOperation, IrSnapshot, IrSubject, IrValue, IrView, UnifiedIr,
};
use archsig_ir::{IrError, IrResult, SnapshotOverlay};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct CollectFieldsInput<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) subjects: &'a [&'a IrSubject],
    pub(crate) ops: &'a [&'a IrOperation],
    pub(crate) overrides: Option<&'a SnapshotOverlay>,
    pub(crate) req: &'a TlaExportRequest,
}

pub(crate) struct TranslateOpsInput<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) ops: &'a [&'a IrOperation],
    pub(crate) subjects_by_entity: &'a BTreeMap<String, Vec<String>>,
    pub(crate) subj_field_to_var: &'a BTreeMap<(String, String), String>,
    pub(crate) all_vars: &'a [String],
    pub(crate) used_top_idents: &'a mut BTreeSet<String>,
    pub(crate) req: &'a TlaExportRequest,
}

struct MissingBoundHint {
    label: String,
    flag: String,
}

pub(crate) type SubjectFieldVarMap = BTreeMap<(String, String), String>;

pub(crate) fn collect_export_fields(
    input: CollectFieldsInput<'_>,
    used_idents: &mut BTreeSet<String>,
    bounded_var_count: &mut u64,
    assumptions: &mut Vec<String>,
) -> IrResult<(Vec<FieldSpec>, SubjectFieldVarMap)> {
    let CollectFieldsInput {
        ir,
        snap,
        subjects,
        ops,
        overrides,
        req,
    } = input;
    let multi_subject = subjects.len() > 1;

    // 1. 全選択主体の型サブセット検査（未対応型は即 exit 69 で fail-closed）
    for subject in subjects {
        for (fname, fstate) in &subject.fields {
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_supported_tla_value_type(ty, &ir.object_model.data_types) {
                return Err(IrError::unsupported(
                    "unsupported_field_type",
                    format!(
                        "unsupported field `{}.{fname}`: TLA+ export supports Z, Bool, nullary finite data enums, and Option<T> over those types only",
                        subject.type_qname
                    ),
                ));
            }
        }
    }

    let mut used_bound_keys = BTreeSet::new();
    let mut missing_bounds: Vec<MissingBoundHint> = Vec::new();
    let mut fields = Vec::new();
    let mut subj_field_to_var = BTreeMap::new();

    for subject in subjects {
        let entity_full = subject.type_qname.as_str();
        let entity_short = entity_full.rsplit('.').next().unwrap_or(entity_full);
        for (short_name, fstate) in &subject.fields {
            let full_name = format!("{entity_full}.{short_name}");
            let subj_key = format!("{}.{short_name}", subject.id);
            let short_ent_key = format!("{entity_short}.{short_name}");
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            let eff = match overrides.and_then(|ov| ov.get_override(&subject.id, short_name)) {
                Some(entry) => entry.as_known(),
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

            let (kind, init_tla, bound) = lower_field_value(
                &FieldLowerSpec {
                    ir,
                    subject,
                    entity_full,
                    short_name,
                    full_name: &full_name,
                    subj_key: &subj_key,
                    short_ent_key: &short_ent_key,
                    fty,
                    val,
                    multi_subject,
                    req,
                },
                FieldLowerAcc {
                    used_bound_keys: &mut used_bound_keys,
                    missing_bounds: &mut missing_bounds,
                    bounded_var_count,
                    assumptions,
                },
            )?;

            if !missing_bounds.is_empty() {
                continue;
            }
            let raw_var = if multi_subject {
                format!("{}_{short_name}", subject.id)
            } else {
                short_name.clone()
            };
            let tla_var = allocate_tla_ident(&raw_var, "v_", used_idents);
            subj_field_to_var.insert((subject.id.clone(), short_name.clone()), tla_var.clone());
            fields.push(FieldSpec {
                subject_id: subject.id.clone(),
                archsig_field: full_name,
                short_field: short_name.clone(),
                tla_var,
                ty: kind,
                init_tla,
                bound,
            });
        }
    }

    // F5: 不足している `--bound` / `--param` キーを 1 件ずつではなく一括報告し、推奨フラグ例を出力する
    let missing_params = collect_missing_param_hints(ir, ops, req);
    if !missing_bounds.is_empty() || !missing_params.is_empty() {
        return Err(build_batch_missing_bounds_error(
            &missing_bounds,
            &missing_params,
        ));
    }

    if let Some(unused) = req
        .bounds
        .keys()
        .find(|k| !used_bound_keys.contains(k.as_str()))
    {
        return Err(IrError::invalid(
            "unused_bound",
            format!("unused --bound key `{unused}` does not match any Z / Option<Z> field"),
        ));
    }
    if fields.is_empty() {
        return Err(IrError::invalid(
            "empty_entity_fields",
            "selected subject(s) have no state fields to export",
        ));
    }
    Ok((fields, subj_field_to_var))
}

struct FieldLowerSpec<'a> {
    ir: &'a UnifiedIr,
    subject: &'a IrSubject,
    entity_full: &'a str,
    short_name: &'a str,
    full_name: &'a str,
    subj_key: &'a str,
    short_ent_key: &'a str,
    fty: &'a ResolvedType,
    val: &'a IrValue,
    multi_subject: bool,
    req: &'a TlaExportRequest,
}

struct FieldLowerAcc<'a> {
    used_bound_keys: &'a mut BTreeSet<String>,
    missing_bounds: &'a mut Vec<MissingBoundHint>,
    bounded_var_count: &'a mut u64,
    assumptions: &'a mut Vec<String>,
}

fn lower_field_value(
    spec: &FieldLowerSpec<'_>,
    acc: FieldLowerAcc<'_>,
) -> IrResult<(ScalarKind, String, Option<IntBound>)> {
    let FieldLowerSpec {
        ir,
        subject,
        entity_full,
        short_name,
        full_name,
        subj_key,
        short_ent_key,
        fty,
        val,
        multi_subject,
        req,
    } = *spec;
    let FieldLowerAcc {
        used_bound_keys,
        missing_bounds,
        bounded_var_count,
        assumptions,
    } = acc;
    let suggest_key = if multi_subject { subj_key } else { short_name };
    match fty {
        ResolvedType::Z => {
            let IrValue::Int(n) = val else {
                return Err(IrError::unsupported(
                    "unsupported_field_value",
                    format!("mismatched value kind on `{full_name}` (expected Z)"),
                ));
            };
            let n_str = n.to_string();
            let Some(b) = resolve_scoped_bound(
                &req.bounds,
                subj_key,
                full_name,
                short_ent_key,
                short_name,
                "--bound",
                used_bound_keys,
            )?
            else {
                let (lo, hi) = suggest_int_range(n_str.parse::<i64>().ok());
                missing_bounds.push(MissingBoundHint {
                    label: format!("{suggest_key} (init={n_str})"),
                    flag: format!("--bound {suggest_key}={lo}..{hi}"),
                });
                return Ok((ScalarKind::Z, n_str, None));
            };
            validate_int_in_bound(&n_str, suggest_key, b)?;
            *bounded_var_count += 1;
            assumptions.push(format!("state_bound:{suggest_key} in {}..{}", b.min, b.max));
            Ok((ScalarKind::Z, n_str, Some(b)))
        }
        ResolvedType::Bool => {
            reject_bound_on_finite(
                &req.bounds,
                subj_key,
                full_name,
                short_ent_key,
                short_name,
                "Bool",
            )?;
            let IrValue::Bool(b) = val else {
                return Err(IrError::unsupported(
                    "unsupported_field_value",
                    format!("mismatched value kind on `{full_name}` (expected Bool)"),
                ));
            };
            let lit = if *b { "TRUE" } else { "FALSE" }.to_owned();
            Ok((ScalarKind::Bool, lit, None))
        }
        ResolvedType::Data(dq) => {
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
            reject_bound_on_finite(
                &req.bounds,
                subj_key,
                full_name,
                short_ent_key,
                short_name,
                "finite enum",
            )?;
            let lit = lower_enum_value(val, dq, &variants, full_name)?;
            Ok((
                ScalarKind::DataEnum {
                    qname: dq.clone(),
                    variants,
                },
                lit,
                None,
            ))
        }
        ResolvedType::Option(inner_ty) => {
            if !is_supported_base_scalar(inner_ty, &ir.object_model.data_types) {
                return Err(IrError::unsupported(
                    "unsupported_field_type",
                    format!(
                        "unsupported Option inner type `{inner_ty:?}` on `{entity_full}.{short_name}`"
                    ),
                ));
            }
            match inner_ty.as_ref() {
                ResolvedType::Z => {
                    let init_n_opt = match val {
                        IrValue::None => None,
                        IrValue::Some(inner) => match inner.as_ref() {
                            IrValue::Int(n) => Some(n.to_string()),
                            _ => {
                                return Err(IrError::unsupported(
                                    "unsupported_field_value",
                                    format!(
                                        "mismatched Option<Z> value on `{}.{short_name}`",
                                        subject.id
                                    ),
                                ));
                            }
                        },
                        _ => {
                            return Err(IrError::unsupported(
                                "unsupported_field_value",
                                format!("mismatched Option<Z> value on `{full_name}`"),
                            ));
                        }
                    };
                    let Some(b) = resolve_scoped_bound(
                        &req.bounds,
                        subj_key,
                        full_name,
                        short_ent_key,
                        short_name,
                        "--bound",
                        used_bound_keys,
                    )?
                    else {
                        let (lo, hi) = suggest_int_range(
                            init_n_opt.as_deref().and_then(|s| s.parse::<i64>().ok()),
                        );
                        let init_lbl = init_n_opt
                            .as_deref()
                            .map(|s| format!("some({s})"))
                            .unwrap_or_else(|| "none".to_owned());
                        missing_bounds.push(MissingBoundHint {
                            label: format!("{suggest_key} (init={init_lbl})"),
                            flag: format!("--bound {suggest_key}={lo}..{hi}"),
                        });
                        return Ok((
                            ScalarKind::Option(Box::new(ScalarKind::Z)),
                            "[tag |-> \"None\"]".to_owned(),
                            None,
                        ));
                    };
                    let init_tla = if let Some(n_str) = init_n_opt {
                        validate_int_in_bound(&n_str, suggest_key, b)?;
                        format!("[tag |-> \"Some\", val |-> {n_str}]")
                    } else {
                        "[tag |-> \"None\"]".to_owned()
                    };
                    *bounded_var_count += 1;
                    assumptions.push(format!("state_bound:{suggest_key} in {}..{}", b.min, b.max));
                    Ok((
                        ScalarKind::Option(Box::new(ScalarKind::Z)),
                        init_tla,
                        Some(b),
                    ))
                }
                ResolvedType::Bool => {
                    reject_bound_on_finite(
                        &req.bounds,
                        subj_key,
                        full_name,
                        short_ent_key,
                        short_name,
                        "Option<Bool>",
                    )?;
                    let init_tla = match val {
                        IrValue::None => "[tag |-> \"None\"]".to_owned(),
                        IrValue::Some(inner) => match inner.as_ref() {
                            IrValue::Bool(b) => format!(
                                "[tag |-> \"Some\", val |-> {}]",
                                if *b { "TRUE" } else { "FALSE" }
                            ),
                            _ => {
                                return Err(IrError::unsupported(
                                    "unsupported_field_value",
                                    format!("mismatched Option<Bool> value on `{full_name}`"),
                                ));
                            }
                        },
                        _ => {
                            return Err(IrError::unsupported(
                                "unsupported_field_value",
                                format!("mismatched Option<Bool> value on `{full_name}`"),
                            ));
                        }
                    };
                    Ok((
                        ScalarKind::Option(Box::new(ScalarKind::Bool)),
                        init_tla,
                        None,
                    ))
                }
                ResolvedType::Data(dq) => {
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
                    reject_bound_on_finite(
                        &req.bounds,
                        subj_key,
                        full_name,
                        short_ent_key,
                        short_name,
                        "Option<enum>",
                    )?;
                    let init_tla = match val {
                        IrValue::None => "[tag |-> \"None\"]".to_owned(),
                        IrValue::Some(inner) => {
                            let inner_lit = lower_enum_value(inner, dq, &variants, full_name)?;
                            format!("[tag |-> \"Some\", val |-> {inner_lit}]")
                        }
                        _ => {
                            return Err(IrError::unsupported(
                                "unsupported_field_value",
                                format!("mismatched Option<{dq}> value on `{full_name}`"),
                            ));
                        }
                    };
                    Ok((
                        ScalarKind::Option(Box::new(ScalarKind::DataEnum {
                            qname: dq.clone(),
                            variants,
                        })),
                        init_tla,
                        None,
                    ))
                }
                _ => Err(IrError::unsupported(
                    "unsupported_field_type",
                    format!("unsupported Option field `{full_name}`"),
                )),
            }
        }
        other => Err(IrError::unsupported(
            "unsupported_field_type",
            format!("unsupported field type `{other:?}` on `{full_name}`"),
        )),
    }
}

fn lower_enum_value(
    val: &IrValue,
    dq: &str,
    variants: &[String],
    full_name: &str,
) -> IrResult<String> {
    let IrValue::Ctor { path, args } = val else {
        return Err(IrError::unsupported(
            "unsupported_field_value",
            format!("mismatched enum value on `{full_name}`"),
        ));
    };
    if !args.is_empty() {
        return Err(IrError::unsupported(
            "unsupported_field_type",
            format!("non-nullary constructor `{path}` is unsupported in TLA+ export"),
        ));
    }
    let ctor_short = path.rsplit('.').next().unwrap_or(path);
    if !variants.iter().any(|v| v == ctor_short) {
        return Err(IrError::invalid(
            "invalid_enum_value",
            format!("constructor `{path}` does not belong to `{dq}`"),
        ));
    }
    Ok(format!("\"{ctor_short}\""))
}

fn validate_int_in_bound(n_str: &str, field_label: &str, b: IntBound) -> IrResult<()> {
    if b.min > b.max {
        return Err(IrError::invalid(
            "invalid_bound",
            format!(
                "invalid bound for `{field_label}`: min ({}) > max ({})",
                b.min, b.max
            ),
        ));
    }
    let in_range = n_str
        .parse::<i128>()
        .is_ok_and(|x| x >= i128::from(b.min) && x <= i128::from(b.max));
    if !in_range {
        return Err(IrError::invalid(
            "init_out_of_bound",
            format!(
                "initial value {n_str} of `{field_label}` is outside declared bound {}..{}",
                b.min, b.max
            ),
        ));
    }
    Ok(())
}

fn reject_bound_on_finite(
    bounds: &BTreeMap<String, IntBound>,
    subj_key: &str,
    full_name: &str,
    short_ent_key: &str,
    short_name: &str,
    ty_label: &str,
) -> IrResult<()> {
    for k in [subj_key, full_name, short_ent_key, short_name] {
        if bounds.contains_key(k) {
            return Err(IrError::invalid(
                "invalid_bound",
                format!(
                    "--bound `{k}` cannot be specified for {ty_label} field `{short_name}` (domain is already finite)"
                ),
            ));
        }
    }
    Ok(())
}

fn suggest_int_range(init: Option<i64>) -> (i64, i64) {
    match init {
        Some(v) => {
            let lo = if v < 0 { v.saturating_sub(5) } else { 0 };
            let hi = if v > 10 { v.saturating_add(10) } else { 10 };
            (lo, hi)
        }
        None => (0, 10),
    }
}

fn collect_missing_param_hints(
    ir: &UnifiedIr,
    ops: &[&IrOperation],
    req: &TlaExportRequest,
) -> Vec<MissingBoundHint> {
    let mut hints = Vec::new();
    let mut seen = BTreeSet::new();
    for op in ops {
        for (pname, pty) in &op.params {
            let needs_bound = match pty {
                ResolvedType::Z => true,
                ResolvedType::Option(inner) => inner.as_ref() == &ResolvedType::Z,
                ResolvedType::Entity(_) => false,
                other if is_supported_tla_value_type(other, &ir.object_model.data_types) => false,
                _ => false,
            };
            if needs_bound {
                let key = format!("{}.{pname}", op.name);
                if !req.param_bounds.contains_key(&key) && seen.insert(key.clone()) {
                    hints.push(MissingBoundHint {
                        label: key.clone(),
                        flag: format!("--param {key}=0..10"),
                    });
                }
            }
        }
    }
    hints
}

fn build_batch_missing_bounds_error(
    missing_bounds: &[MissingBoundHint],
    missing_params: &[MissingBoundHint],
) -> IrError {
    let code = if !missing_bounds.is_empty() {
        "missing_bound"
    } else {
        "missing_param_bound"
    };
    let mut labels = Vec::with_capacity(missing_bounds.len() + missing_params.len());
    let mut flags = Vec::with_capacity(missing_bounds.len() + missing_params.len());
    for h in missing_bounds.iter().chain(missing_params.iter()) {
        labels.push(h.label.as_str());
        flags.push(h.flag.as_str());
    }
    IrError::invalid(
        code,
        format!(
            "missing explicit finite bound(s) for {} key(s): {}; pass: {}",
            labels.len(),
            labels.join(", "),
            flags.join(" ")
        ),
    )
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
        subjects_by_entity,
        subj_field_to_var,
        all_vars,
        used_top_idents,
        req,
    } = input;
    let mut actions = Vec::new();
    let mut used_param_keys = BTreeSet::new();
    let mut recorded_param_keys = BTreeSet::new();

    for op in ops {
        let mut entity_params: Vec<(String, String)> = Vec::new();
        let mut scalar_params: Vec<(String, &ResolvedType)> = Vec::new();
        for (pname, pty) in &op.params {
            match pty {
                ResolvedType::Entity(ent) => entity_params.push((pname.clone(), ent.clone())),
                other => scalar_params.push((pname.clone(), other)),
            }
        }
        if entity_params.is_empty() {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` has no entity parameter", op.qname),
            ));
        }

        // スカラーパラメータの境界と型を検証（1 操作につき 1 回だけ bounded_var_count / assumptions に計上）
        let mut scalar_binders_spec: Vec<(String, String)> = Vec::new();
        for (pname, pty) in &scalar_params {
            let key = format!("{}.{pname}", op.name);
            let dom_str = match pty {
                ResolvedType::Bool => {
                    if req.param_bounds.contains_key(&key) {
                        return Err(IrError::invalid(
                            "invalid_param_bound",
                            format!("--param cannot be specified for Bool parameter `{key}`"),
                        ));
                    }
                    "BOOLEAN".to_owned()
                }
                ResolvedType::Z => {
                    let b = req.param_bounds.get(&key).copied().ok_or_else(|| {
                        IrError::invalid(
                            "missing_param_bound",
                            format!("missing explicit bound for `{key}`: pass --param {key}=0..10"),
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
                    if recorded_param_keys.insert(key.clone()) {
                        *bounded_var_count += 1;
                        assumptions.push(format!("param_domain:{key} in {}..{}", b.min, b.max));
                    }
                    format!("{}..{}", b.min, b.max)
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
                    format!("{{{}}}", quoted.join(", "))
                }
                ResolvedType::Option(inner) => {
                    if !is_supported_base_scalar(inner, &ir.object_model.data_types) {
                        return Err(IrError::unsupported(
                            "unsupported_param_type",
                            format!(
                                "unsupported parameter `{pname}` type `Option<{inner:?}>` on `{}`",
                                op.qname
                            ),
                        ));
                    }
                    match inner.as_ref() {
                        ResolvedType::Z => {
                            let b = req.param_bounds.get(&key).copied().ok_or_else(|| {
                                IrError::invalid(
                                    "missing_param_bound",
                                    format!(
                                        "missing explicit bound for `{key}`: pass --param {key}=0..10"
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
                            if recorded_param_keys.insert(key.clone()) {
                                *bounded_var_count += 1;
                                assumptions
                                    .push(format!("param_domain:{key} in {}..{}", b.min, b.max));
                            }
                            ScalarKind::Option(Box::new(ScalarKind::Z)).tla_domain(Some(b))
                        }
                        ResolvedType::Bool => {
                            if req.param_bounds.contains_key(&key) {
                                return Err(IrError::invalid(
                                    "invalid_param_bound",
                                    format!(
                                        "--param cannot be specified for Option<Bool> parameter `{key}`"
                                    ),
                                ));
                            }
                            ScalarKind::Option(Box::new(ScalarKind::Bool)).tla_domain(None)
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
                                        "unsupported parameter `{pname}` type `Option<{dq}>` on `{}`",
                                        op.qname
                                    ),
                                ));
                            };
                            if req.param_bounds.contains_key(&key) {
                                return Err(IrError::invalid(
                                    "invalid_param_bound",
                                    format!(
                                        "--param cannot be specified for Option<enum> parameter `{key}`"
                                    ),
                                ));
                            }
                            ScalarKind::Option(Box::new(ScalarKind::DataEnum {
                                qname: dq.clone(),
                                variants,
                            }))
                            .tla_domain(None)
                        }
                        _ => unreachable!(),
                    }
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
            };
            scalar_binders_spec.push((pname.clone(), dom_str));
        }

        // エンティティ仮引数に対応する主体直積を生成
        let all_tuples = build_subject_tuples(&entity_params, subjects_by_entity, &op.qname)?;
        // 同一エンティティ型の 2 仮引数が同じフィールドを両方更新するペア (i, j) のみ自己エイリアス (t[i] == t[j]) を除外
        let conflict_pairs = conflicting_shared_mutation_param_pairs(&entity_params, op);
        let tuples: Vec<Vec<(String, String)>> = if conflict_pairs.is_empty() {
            all_tuples
        } else {
            let orig_len = all_tuples.len();
            let filtered: Vec<_> = all_tuples
                .into_iter()
                .filter(|t| conflict_pairs.iter().all(|&(i, j)| t[i].1 != t[j].1))
                .collect();
            if filtered.is_empty() {
                return Err(IrError::invalid(
                    "insufficient_subjects_for_non_aliasing_op",
                    format!(
                        "operation `{}` updates the same field on multiple parameters of the same entity and requires distinct subjects for all conflicting parameters",
                        op.qname
                    ),
                ));
            }
            if filtered.len() < orig_len {
                assumptions.push(format!("non_aliasing_shared_mutation:{}", op.qname));
            }
            filtered
        };

        let multi_tuple = tuples.len() > 1;
        for tup in &tuples {
            let mut act_idents = used_top_idents.clone();
            let mut extra_param_to_tla = BTreeMap::new();
            let mut quant_binders = Vec::new();
            for (pname, dom_str) in &scalar_binders_spec {
                let tla_param = allocate_tla_ident(pname, "p_", &mut act_idents);
                extra_param_to_tla.insert(pname.clone(), tla_param.clone());
                quant_binders.push(format!("{tla_param} \\in {dom_str}"));
            }
            let ent_map: BTreeMap<String, String> = tup.iter().cloned().collect();
            let ctx = ExprContext {
                decl_name: &op.qname,
                entity_param_to_subject: &ent_map,
                subj_field_to_var,
                extra_param_to_tla: &extra_param_to_tla,
                law_module: &op.module,
                views: &ir.visibility_cover.views,
                data_types: &ir.object_model.data_types,
            };
            let mut conjuncts = Vec::new();
            if let Some(g) = &op.when_expr {
                collect_called_view_qnames(g, &op.module, &ir.visibility_cover.views, used_views);
                conjuncts.push(
                    translate_expr_with_idents(&ctx, g, &mut act_idents)
                        .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?,
                );
            }
            let mut updated_vars = BTreeSet::new();
            for pa in &op.post_assigns {
                let Some(target_subj) = ent_map.get(&pa.target) else {
                    return Err(IrError::unsupported(
                        "unsupported_post_assign",
                        format!(
                            "operation `{}` updates non-target `{}.{}`",
                            op.qname, pa.target, pa.field
                        ),
                    ));
                };
                let Some(tla_var) = subj_field_to_var.get(&(target_subj.clone(), pa.field.clone()))
                else {
                    return Err(IrError::unsupported(
                        "unsupported_post_assign",
                        format!(
                            "operation `{}` updates unknown or non-scalar field `{}.{}`",
                            op.qname, pa.target, pa.field
                        ),
                    ));
                };
                if !updated_vars.insert(tla_var.clone()) {
                    return Err(IrError::invalid(
                        "duplicate_post_assign",
                        format!(
                            "operation `{}` updates `{target_subj}.{}` (`{tla_var}`) more than once",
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
                let rhs_tla = translate_expr_with_idents(&ctx, &pa.value, &mut act_idents)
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
            let raw_action_name = if multi_tuple {
                let suffix = tup
                    .iter()
                    .map(|(_, s)| s.as_str())
                    .collect::<Vec<_>>()
                    .join("_");
                format!("Action_{}_{suffix}", op.name)
            } else {
                format!("Action_{}", op.name)
            };
            let tla_action = allocate_tla_ident(&raw_action_name, "Action_", used_top_idents);
            actions.push(ActionSpec {
                archsig_operation: op.qname.clone(),
                short_name: op.name.clone(),
                tla_action,
                tla_body,
            });
        }
    }

    if let Some(unused) = req
        .param_bounds
        .keys()
        .find(|k| !used_param_keys.contains(k.as_str()))
    {
        return Err(IrError::invalid(
            "unused_param_bound",
            format!(
                "unused --param key `{unused}` does not match any Z / Option<Z> parameter of `{}`",
                req.law_module
            ),
        ));
    }
    Ok(actions)
}

fn conflicting_shared_mutation_param_pairs(
    entity_params: &[(String, String)],
    op: &IrOperation,
) -> Vec<(usize, usize)> {
    let mut param_info: BTreeMap<&str, (usize, &str)> = BTreeMap::new();
    for (idx, (p, e)) in entity_params.iter().enumerate() {
        param_info.insert(p.as_str(), (idx, e.as_str()));
    }
    let mut writers: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
    for pa in &op.post_assigns {
        if let Some(&(idx, ent)) = param_info.get(pa.target.as_str()) {
            writers
                .entry((ent, pa.field.as_str()))
                .or_default()
                .push(idx);
        }
    }
    let mut pairs = BTreeSet::new();
    for idxs in writers.values() {
        for a in 0..idxs.len() {
            for b in (a + 1)..idxs.len() {
                let (i, j) = (idxs[a], idxs[b]);
                if i != j {
                    pairs.insert((i.min(j), i.max(j)));
                }
            }
        }
    }
    pairs.into_iter().collect()
}

pub(crate) fn translate_invariants(
    ir: &UnifiedIr,
    req_invs: &[&IrInvariant],
    subjects_by_entity: &BTreeMap<String, Vec<String>>,
    subj_field_to_var: &BTreeMap<(String, String), String>,
    inv_tla_names: &BTreeMap<String, String>,
    used_top_idents: &BTreeSet<String>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<Vec<InvariantSpec>> {
    let mut out = Vec::with_capacity(req_invs.len());
    for inv in req_invs {
        if !inv.scalar_params.is_empty() || inv.entity_params.is_empty() {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                format!(
                    "required invariant `{}` must take entity parameters only for TLA+ export",
                    inv.qname
                ),
            ));
        }
        let mut ent_params = Vec::with_capacity(inv.entity_params.len());
        for (ep, ty) in &inv.entity_params {
            let ResolvedType::Entity(ent) = ty else {
                return Err(IrError::unsupported(
                    "unsupported_invariant",
                    format!(
                        "required invariant `{}` parameter `{ep}` must be an entity",
                        inv.qname
                    ),
                ));
            };
            ent_params.push((ep.clone(), ent.clone()));
        }
        let full_tla = translate_bool_over_tuples(
            &TupleBoolTranslateEnv {
                ir,
                subjects_by_entity,
                subj_field_to_var,
                used_top_idents,
            },
            &TupleBoolTarget {
                decl_qname: &inv.qname,
                module: &inv.module,
                ent_params: &ent_params,
                when_expr: inv.when_expr.as_ref(),
                body_expr: &inv.body,
            },
            used_views,
        )?;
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

pub(crate) fn translate_state_constraints(
    ir: &UnifiedIr,
    views: &[&IrView],
    subjects_by_entity: &BTreeMap<String, Vec<String>>,
    subj_field_to_var: &BTreeMap<(String, String), String>,
    sc_tla_names: &BTreeMap<String, String>,
    used_top_idents: &BTreeSet<String>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<Vec<StateConstraintSpec>> {
    let env = TupleBoolTranslateEnv {
        ir,
        subjects_by_entity,
        subj_field_to_var,
        used_top_idents,
    };
    let mut out = Vec::with_capacity(views.len());
    for view in views {
        let ent_params = extract_view_entity_params(view, "--state-constraint")?;
        used_views.insert(view.qname.clone());
        let body = translate_bool_over_tuples(
            &env,
            &TupleBoolTarget {
                decl_qname: &view.qname,
                module: &view.module,
                ent_params: &ent_params,
                when_expr: None,
                body_expr: &view.body,
            },
            used_views,
        )?;
        let tla_constraint = sc_tla_names
            .get(&view.qname)
            .cloned()
            .unwrap_or_else(|| format!("StateConstraint_{}", view.name));
        out.push(StateConstraintSpec {
            archsig_view: view.qname.clone(),
            short_name: view.name.clone(),
            tla_constraint,
            tla_body: body,
        });
    }
    Ok(out)
}

pub(crate) fn translate_eventually_properties(
    ir: &UnifiedIr,
    views: &[&IrView],
    subjects_by_entity: &BTreeMap<String, Vec<String>>,
    subj_field_to_var: &BTreeMap<(String, String), String>,
    prop_tla_names: &BTreeMap<String, String>,
    used_top_idents: &BTreeSet<String>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<Vec<PropertySpec>> {
    let env = TupleBoolTranslateEnv {
        ir,
        subjects_by_entity,
        subj_field_to_var,
        used_top_idents,
    };
    let mut out = Vec::with_capacity(views.len());
    for view in views {
        let ent_params = extract_view_entity_params(view, "--eventually")?;
        used_views.insert(view.qname.clone());
        let body = translate_bool_over_tuples(
            &env,
            &TupleBoolTarget {
                decl_qname: &view.qname,
                module: &view.module,
                ent_params: &ent_params,
                when_expr: None,
                body_expr: &view.body,
            },
            used_views,
        )?;
        let tla_property = prop_tla_names
            .get(&view.qname)
            .cloned()
            .unwrap_or_else(|| format!("Prop_{}", view.name));
        out.push(PropertySpec {
            archsig_view: view.qname.clone(),
            short_name: view.name.clone(),
            tla_property,
            tla_body: body,
        });
    }
    Ok(out)
}

fn extract_view_entity_params(view: &IrView, flag_name: &str) -> IrResult<Vec<(String, String)>> {
    if view.ret_ty != ResolvedType::Bool {
        return Err(IrError::unsupported(
            "invalid_projection_view",
            format!(
                "{flag_name} view `{}` must return `Bool` (got `{:?}`)",
                view.qname, view.ret_ty
            ),
        ));
    }
    let mut ent_params = Vec::with_capacity(view.params.len());
    for (pname, pty) in &view.params {
        let ResolvedType::Entity(ent) = pty else {
            return Err(IrError::unsupported(
                "invalid_projection_view",
                format!(
                    "{flag_name} view `{}` parameter `{pname}` must be an entity (got `{pty:?}`)",
                    view.qname
                ),
            ));
        };
        ent_params.push((pname.clone(), ent.clone()));
    }
    Ok(ent_params)
}

struct TupleBoolTranslateEnv<'a> {
    ir: &'a UnifiedIr,
    subjects_by_entity: &'a BTreeMap<String, Vec<String>>,
    subj_field_to_var: &'a BTreeMap<(String, String), String>,
    used_top_idents: &'a BTreeSet<String>,
}

struct TupleBoolTarget<'a> {
    decl_qname: &'a str,
    module: &'a str,
    ent_params: &'a [(String, String)],
    when_expr: Option<&'a archsig_ir::TypedExpr>,
    body_expr: &'a archsig_ir::TypedExpr,
}

fn translate_bool_over_tuples(
    env: &TupleBoolTranslateEnv<'_>,
    target: &TupleBoolTarget<'_>,
    used_views: &mut BTreeSet<String>,
) -> IrResult<String> {
    let TupleBoolTranslateEnv {
        ir,
        subjects_by_entity,
        subj_field_to_var,
        used_top_idents,
    } = *env;
    let TupleBoolTarget {
        decl_qname,
        module,
        ent_params,
        when_expr,
        body_expr,
    } = *target;
    let tuples = if ent_params.is_empty() {
        vec![Vec::new()]
    } else {
        build_subject_tuples(ent_params, subjects_by_entity, decl_qname)?
    };
    let empty_extra = BTreeMap::new();
    let mut parts = Vec::with_capacity(tuples.len());
    for tup in &tuples {
        let ent_map: BTreeMap<String, String> = tup.iter().cloned().collect();
        let mut local_idents = used_top_idents.clone();
        let ctx = ExprContext {
            decl_name: decl_qname,
            entity_param_to_subject: &ent_map,
            subj_field_to_var,
            extra_param_to_tla: &empty_extra,
            law_module: module,
            views: &ir.visibility_cover.views,
            data_types: &ir.object_model.data_types,
        };
        collect_called_view_qnames(body_expr, module, &ir.visibility_cover.views, used_views);
        let body_tla = translate_expr_with_idents(&ctx, body_expr, &mut local_idents)
            .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?;
        let part = if let Some(g) = when_expr {
            collect_called_view_qnames(g, module, &ir.visibility_cover.views, used_views);
            let g_tla = translate_expr_with_idents(&ctx, g, &mut local_idents)
                .map_err(|msg| IrError::unsupported("unsupported_expr", msg))?;
            format!("({g_tla} => {body_tla})")
        } else {
            body_tla
        };
        parts.push(part);
    }
    if parts.len() == 1 {
        Ok(parts.remove(0))
    } else {
        Ok(format!("({})", parts.join(" /\\ ")))
    }
}

fn build_subject_tuples(
    entity_params: &[(String, String)],
    subjects_by_entity: &BTreeMap<String, Vec<String>>,
    decl_qname: &str,
) -> IrResult<Vec<Vec<(String, String)>>> {
    let mut acc: Vec<Vec<(String, String)>> = vec![Vec::new()];
    for (pname, ent) in entity_params {
        let Some(subjs) = subjects_by_entity.get(ent) else {
            return Err(IrError::invalid(
                "missing_subject_for_entity",
                format!(
                    "declaration `{decl_qname}` requires entity `{ent}` which has no selected subject"
                ),
            ));
        };
        if subjs.is_empty() {
            return Err(IrError::invalid(
                "missing_subject_for_entity",
                format!(
                    "declaration `{decl_qname}` requires entity `{ent}` which has no selected subject"
                ),
            ));
        }
        let mut next = Vec::with_capacity(acc.len() * subjs.len());
        for prefix in &acc {
            for sid in subjs {
                let mut row = prefix.clone();
                row.push((pname.clone(), sid.clone()));
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc)
}

fn resolve_scoped_bound(
    map: &BTreeMap<String, IntBound>,
    subj_key: &str,
    full_name: &str,
    short_ent_key: &str,
    short_name: &str,
    flag_name: &str,
    used_keys: &mut BTreeSet<String>,
) -> IrResult<Option<IntBound>> {
    let mut candidates: Vec<&str> = Vec::new();
    for k in [subj_key, full_name, short_ent_key, short_name] {
        if !candidates.contains(&k) {
            candidates.push(k);
        }
    }
    let matched: Vec<(&str, IntBound)> = candidates
        .into_iter()
        .filter_map(|k| map.get(k).copied().map(|b| (k, b)))
        .collect();
    match matched.as_slice() {
        [] => Ok(None),
        [(k, b)] => {
            used_keys.insert((*k).to_owned());
            Ok(Some(*b))
        }
        [(k1, _), (k2, _), ..] => Err(IrError::invalid(
            "conflicting_bound",
            format!("conflicting {flag_name} entries for `{k1}` and `{k2}`"),
        )),
    }
}
