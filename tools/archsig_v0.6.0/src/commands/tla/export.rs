//! `archsig tla export`: 検査済み ArchSig 3 入力から対応表付き TLA+ 仕様（`.tla` / `.cfg` / `tla-mapping.json`）を生成する。

use super::expr::{ExprContext, translate_expr};
use super::render::{
    ActionSpec, FieldSpec, LawSpec, ScalarKind, build_mapping_json, render_tla_cfg,
    render_tla_module,
};
use super::{
    TLA_EXPORT_FORMAT, allocate_tla_ident, check_control, encode_pretty_json, invalid_issue,
    is_valid_tla_module_name, publish_output_dir, unsupported_issue, validate_output_dir,
};
use crate::cli::{IntBound, TlaExportArgs, active_out_options, emit_progress};
use crate::commands::{CommandOutput, read_bounded};
use crate::run::{Signals, output};
use archsig_common::canonical::{Json, sha256_digest};
use archsig_common::control::Control;
use archsig_common::issue::Code;
use archsig_common::types::Type;
use archsig_input::archmap::{Slot, Value};
use archsig_input::input::{InputSources, InputStatus, check_inputs};
use archsig_input::law::ast::{ExprKind, Role};
use archsig_input::law::model::Signature;
use archsig_input::result::Status;
use std::collections::{BTreeMap, BTreeSet};

pub fn execute(
    args: &TlaExportArgs,
    max_file_bytes: u64,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<CommandOutput, crate::run::Outcome> {
    let out_opts = active_out_options();
    validate_output_dir(&args.out, out_opts, signals)?;
    check_control(control, signals)?;

    emit_progress("tla export: reading and checking ArchSig 3-input bundle");
    let mut def_bytes = Vec::with_capacity(args.atom_definitions.len());
    for path in &args.atom_definitions {
        check_control(control, signals)?;
        def_bytes.push(read_bounded(path, max_file_bytes, signals)?);
    }
    let law_bytes = read_bounded(&args.law, max_file_bytes, signals)?;
    let map_bytes = read_bounded(&args.archmap, max_file_bytes, signals)?;

    let sources = InputSources::from_bytes(def_bytes, law_bytes, map_bytes);
    let checked = check_inputs(sources, control).map_err(|failure| {
        if failure.status() == InputStatus::Interrupted
            && let Some(sig) = control.stop_reason()
        {
            return output::without_result(
                signals,
                Status::Interrupted,
                vec![archsig_input::result::ResultIssue::Cancelled(sig)],
            );
        }
        let (status, code) = match failure.status() {
            InputStatus::Invalid => (Status::Invalid, 65),
            InputStatus::Unsupported => (Status::Unsupported, 69),
            InputStatus::Interrupted | InputStatus::Error => (Status::Error, 70),
        };
        let mut outcome = output::notify(
            signals,
            status,
            code,
            control.stop_reason(),
            failure.issues().to_vec(),
        );
        crate::run::diagnostics::decorate_outcome_with_sources(&mut outcome, failure.sources());
        outcome
    })?;
    check_control(control, signals)?;

    let law = checked.law();
    let archmap = checked.archmap();

    // 1. 対象 reading 内の宣言を収集
    let reading_decls: Vec<_> = law
        .declarations()
        .values()
        .filter(|d| d.reading == args.reading)
        .collect();
    if reading_decls.is_empty() {
        return Err(invalid_issue(
            signals,
            Code::Reference,
            format!("reading `{}` not found in Law input", args.reading),
        ));
    }

    // 2. 対象 entity 型を change / required law の第 1 引数から一意に決定（optional law は除外対象なので含めない）
    let mut entity_candidates: BTreeSet<String> = BTreeSet::new();
    for decl in &reading_decls {
        match &decl.signature {
            Signature::Change { params, .. } => {
                if let Some(first) = params.first()
                    && let Type::Ref(ent) = &first.ty
                {
                    entity_candidates.insert(ent.clone());
                }
            }
            Signature::Law {
                role: Role::Required,
                params,
                ..
            } => {
                if let Some(first) = params.first()
                    && let Type::Ref(ent) = &first.ty
                {
                    entity_candidates.insert(ent.clone());
                }
            }
            _ => {}
        }
    }
    if entity_candidates.len() != 1 {
        return Err(unsupported_issue(
            signals,
            format!(
                "reading `{}` must target exactly one entity type for TLA+ export (found {})",
                args.reading,
                entity_candidates.len()
            ),
        ));
    }
    let Some(entity_full) = entity_candidates.into_iter().next() else {
        unreachable!("len == 1 checked above");
    };

    // 3. 対象 snapshot と subject を解決し、元の origin.mode とモジュール名を確定
    let snapshot = if let Some(sid) = &args.snapshot {
        archmap
            .snapshots()
            .iter()
            .find(|s| s.id == *sid)
            .ok_or_else(|| {
                invalid_issue(
                    signals,
                    Code::Reference,
                    format!("snapshot `{sid}` not found in ArchMap"),
                )
            })?
    } else if archmap.snapshots().len() == 1 {
        &archmap.snapshots()[0]
    } else {
        return Err(invalid_issue(
            signals,
            Code::Reference,
            format!(
                "ArchMap has {} snapshots; pass --snapshot ID explicitly",
                archmap.snapshots().len()
            ),
        ));
    };

    let source_origin_mode = archmap
        .origins()
        .iter()
        .find(|o| o.id == snapshot.origin)
        .map(|o| o.mode.wire())
        .unwrap_or("proposed");

    let subject = if let Some(sub_id) = &args.subject {
        snapshot
            .subjects
            .iter()
            .find(|s| s.id == *sub_id && s.ty.as_str() == entity_full)
            .ok_or_else(|| {
                invalid_issue(
                    signals,
                    Code::Reference,
                    format!(
                        "subject `{sub_id}` of entity `{entity_full}` not found in snapshot `{}`",
                        snapshot.id
                    ),
                )
            })?
    } else {
        let matching: Vec<_> = snapshot
            .subjects
            .iter()
            .filter(|s| s.ty.as_str() == entity_full)
            .collect();
        if matching.len() == 1 {
            matching[0]
        } else {
            return Err(invalid_issue(
                signals,
                Code::Reference,
                format!(
                    "snapshot `{}` has {} subject(s) of `{entity_full}`; pass --subject ID explicitly",
                    snapshot.id,
                    matching.len()
                ),
            ));
        }
    };

    let module_name = args
        .module
        .clone()
        .unwrap_or_else(|| format!("{}_{}", args.reading, snapshot.id));
    if !is_valid_tla_module_name(&module_name) {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "invalid TLA+ module name `{module_name}`: must match [A-Za-z][A-Za-z0-9_]* and not collide with TLA+ reserved identifiers"
            ),
        ));
    }

    // 4. Entity フィールドの型を先に全件検査（宣言順に依らず非対応型を exit 69 で即時拒否）
    for fld in &subject.fields {
        if !matches!(fld.ty, Type::Z | Type::Bool) {
            return Err(unsupported_issue(
                signals,
                format!(
                    "unsupported field type `{}` on `{}`: minimal TLA+ export supports scalar Z and Bool fields only",
                    fld.ty.wire().canonical(),
                    fld.name.as_str()
                ),
            ));
        }
    }

    // 5. Entity フィールドの観測値・有限境界を厳格検査（未観測・境界欠落・短名/完全名重複は fail-closed）
    let entity_prefix = format!("{entity_full}.");
    let mut fields: Vec<FieldSpec> = Vec::new();
    let mut field_to_var: BTreeMap<String, String> = BTreeMap::new();
    let mut used_top_idents: BTreeSet<String> = BTreeSet::new();
    used_top_idents.insert(module_name.clone());

    let mut used_bound_keys: BTreeSet<String> = BTreeSet::new();
    let mut bounded_var_count: u64 = 0;
    let mut assumptions: Vec<String> = Vec::new();

    for fld in &subject.fields {
        let full_name = fld.name.as_str().to_owned();
        let short_name = full_name
            .strip_prefix(&entity_prefix)
            .unwrap_or(&full_name)
            .to_owned();
        let kind = match &fld.ty {
            Type::Z => ScalarKind::Z,
            Type::Bool => ScalarKind::Bool,
            _ => unreachable!("checked above"),
        };
        let Slot::Known { value, .. } = &fld.slot else {
            return Err(invalid_issue(
                signals,
                Code::InconsistentObservation,
                format!(
                    "unobserved field `{full_name}` on @{}/{}: TLA+ export never fills missing observations with defaults",
                    snapshot.id, subject.id
                ),
            ));
        };
        let (init_tla, bound) = match (kind, value) {
            (ScalarKind::Z, Value::Z(n)) => {
                let bound = resolve_unique_bound(
                    &args.bounds,
                    &short_name,
                    &full_name,
                    "--bound",
                    &mut used_bound_keys,
                )
                .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
                if bound.min > bound.max {
                    return Err(invalid_issue(
                        signals,
                        Code::Syntax,
                        format!(
                            "invalid bound for `{short_name}`: min ({}) > max ({})",
                            bound.min, bound.max
                        ),
                    ));
                }
                let n_str = n.to_string();
                let in_range = n_str
                    .parse::<i128>()
                    .is_ok_and(|v| v >= i128::from(bound.min) && v <= i128::from(bound.max));
                if !in_range {
                    return Err(invalid_issue(
                        signals,
                        Code::Syntax,
                        format!(
                            "initial value {n_str} of `{short_name}` is outside declared bound {}..{}",
                            bound.min, bound.max
                        ),
                    ));
                }
                bounded_var_count += 1;
                assumptions.push(format!(
                    "state_bound:{short_name} in {}..{}",
                    bound.min, bound.max
                ));
                (n_str, Some(bound))
            }
            (ScalarKind::Bool, Value::Bool(b)) => {
                if args.bounds.contains_key(&short_name) || args.bounds.contains_key(&full_name) {
                    return Err(invalid_issue(
                        signals,
                        Code::Syntax,
                        format!(
                            "--bound cannot be specified for Bool field `{short_name}` (BOOLEAN domain is already exact and finite)"
                        ),
                    ));
                }
                (if *b { "TRUE" } else { "FALSE" }.to_owned(), None)
            }
            _ => {
                return Err(unsupported_issue(
                    signals,
                    format!("mismatched value representation on `{full_name}`"),
                ));
            }
        };
        let tla_var = allocate_tla_ident(&short_name, "v_", &mut used_top_idents);
        field_to_var.insert(short_name.clone(), tla_var.clone());
        fields.push(FieldSpec {
            short_name,
            full_name,
            tla_var,
            ty: kind,
            init_tla,
            bound,
        });
    }

    if let Some(unused_key) = args
        .bounds
        .keys()
        .find(|k| !used_bound_keys.contains(k.as_str()))
    {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "unused --bound key `{unused_key}` does not match any Z field of `{entity_full}`"
            ),
        ));
    }

    if fields.is_empty() {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!("entity `{entity_full}` has no state fields to export"),
        ));
    }

    check_control(control, signals)?;

    // 6. `change` 宣言 → TLA+ アクション、`law required` → TLA+ 不変条件へ変換
    let mut actions: Vec<ActionSpec> = Vec::new();
    let mut laws: Vec<LawSpec> = Vec::new();
    let mut excluded_optional_laws: Vec<String> = Vec::new();
    let all_vars: Vec<String> = fields.iter().map(|f| f.tla_var.clone()).collect();
    let mut used_param_keys: BTreeSet<String> = BTreeSet::new();

    // 先にアクション名と不変条件名を `used_top_idents` に確保し、状態変数・モジュール名・パラメータとの衝突を防ぐ
    let mut action_tla_names: BTreeMap<String, String> = BTreeMap::new();
    let mut inv_tla_names: BTreeMap<String, String> = BTreeMap::new();
    for decl in &reading_decls {
        let short_name = decl
            .name
            .rsplit('.')
            .next()
            .unwrap_or(&decl.name)
            .to_owned();
        match &decl.signature {
            Signature::Change { .. } => {
                let name = allocate_tla_ident(
                    &format!("Action_{short_name}"),
                    "Action_",
                    &mut used_top_idents,
                );
                action_tla_names.insert(decl.name.clone(), name);
            }
            Signature::Law {
                role: Role::Required,
                ..
            } => {
                let name = allocate_tla_ident(
                    &format!("Inv_{short_name}"),
                    "Inv_",
                    &mut used_top_idents,
                );
                inv_tla_names.insert(decl.name.clone(), name);
            }
            _ => {}
        }
    }

    for decl in &reading_decls {
        check_control(control, signals)?;
        let short_name = decl
            .name
            .rsplit('.')
            .next()
            .unwrap_or(&decl.name)
            .to_owned();
        match &decl.signature {
            Signature::Change {
                params,
                guard,
                body,
            } => {
                let Some(first) = params.first() else {
                    return Err(unsupported_issue(
                        signals,
                        format!("change `{}` has no entity parameter", decl.name),
                    ));
                };
                if first.ty != Type::Ref(entity_full.clone()) {
                    return Err(unsupported_issue(
                        signals,
                        format!("change `{}` targets a different entity", decl.name),
                    ));
                }
                let mut action_used_idents = used_top_idents.clone();
                let mut extra_param_to_tla = BTreeMap::new();
                let mut quant_binders = Vec::new();
                for p in params.iter().skip(1) {
                    let tla_param = allocate_tla_ident(&p.name, "p_", &mut action_used_idents);
                    extra_param_to_tla.insert(p.name.clone(), tla_param.clone());
                    let key_full = format!("{short_name}.{}", p.name);
                    match &p.ty {
                        Type::Bool => {
                            if args.param_bounds.contains_key(&key_full) {
                                return Err(invalid_issue(
                                    signals,
                                    Code::Syntax,
                                    format!(
                                        "--param cannot be specified for Bool parameter `{key_full}` (BOOLEAN domain is already exact and finite)"
                                    ),
                                ));
                            }
                            quant_binders.push(format!("{tla_param} \\in BOOLEAN"));
                        }
                        Type::Z => {
                            let bound = args.param_bounds.get(&key_full).copied().ok_or_else(|| {
                                invalid_issue(
                                    signals,
                                    Code::Syntax,
                                    format!(
                                        "missing explicit finite bound for `{key_full}`: pass --param {key_full}=MIN..MAX"
                                    ),
                                )
                            })?;
                            used_param_keys.insert(key_full.clone());
                            if bound.min > bound.max {
                                return Err(invalid_issue(
                                    signals,
                                    Code::Syntax,
                                    format!(
                                        "invalid param bound for `{key_full}`: min ({}) > max ({})",
                                        bound.min, bound.max
                                    ),
                                ));
                            }
                            bounded_var_count += 1;
                            assumptions.push(format!(
                                "param_domain:{key_full} in {}..{}",
                                bound.min, bound.max
                            ));
                            quant_binders
                                .push(format!("{tla_param} \\in {}..{}", bound.min, bound.max));
                        }
                        other => {
                            return Err(unsupported_issue(
                                signals,
                                format!(
                                    "unsupported parameter type `{}` on change `{}` parameter `{}`",
                                    other.wire().canonical(),
                                    decl.name,
                                    p.name
                                ),
                            ));
                        }
                    }
                }
                let ctx = ExprContext {
                    decl_name: &decl.name,
                    entity_param: &first.name,
                    field_to_var: &field_to_var,
                    extra_param_to_tla: &extra_param_to_tla,
                    exprs: law.exprs(),
                };
                let body_expr = law.exprs().get(*body).ok_or_else(|| {
                    unsupported_issue(
                        signals,
                        format!("invalid body expression on change `{}`", decl.name),
                    )
                })?;
                let ExprKind::With { base, updates } = &body_expr.kind else {
                    return Err(unsupported_issue(
                        signals,
                        format!(
                            "change `{}` body must be `{param} with {{ ... }}` for TLA+ export",
                            decl.name,
                            param = first.name
                        ),
                    ));
                };
                let base_ok = matches!(
                    law.exprs().get(*base).map(|e| &e.kind),
                    Some(ExprKind::Dotted(parts)) if parts.len() == 1 && parts[0].name == first.name
                );
                if !base_ok {
                    return Err(unsupported_issue(
                        signals,
                        format!(
                            "change `{}` `with` base must be entity parameter `{}`",
                            decl.name, first.name
                        ),
                    ));
                }

                let mut conjuncts = Vec::new();
                if let Some(g) = guard {
                    let g_tla =
                        translate_expr(&ctx, *g).map_err(|msg| unsupported_issue(signals, msg))?;
                    conjuncts.push(g_tla);
                }
                let mut updated_vars = BTreeSet::new();
                for (ufield, uexpr) in updates {
                    let Some(tla_var) = field_to_var.get(&ufield.name) else {
                        return Err(unsupported_issue(
                            signals,
                            format!(
                                "change `{}` updates unknown or unsupported field `{}`",
                                decl.name, ufield.name
                            ),
                        ));
                    };
                    let rhs_tla = translate_expr(&ctx, *uexpr)
                        .map_err(|msg| unsupported_issue(signals, msg))?;
                    updated_vars.insert(tla_var.clone());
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
                let tla_action = action_tla_names
                    .get(&decl.name)
                    .cloned()
                    .unwrap_or_else(|| format!("Action_{short_name}"));
                actions.push(ActionSpec {
                    archsig_name: decl.name.clone(),
                    tla_action,
                    short_name,
                    tla_body,
                });
            }
            Signature::Law {
                role,
                params,
                guard,
                body,
            } => {
                if *role == Role::Optional {
                    excluded_optional_laws.push(decl.name.clone());
                    continue;
                }
                if params.len() != 1 || params[0].ty != Type::Ref(entity_full.clone()) {
                    return Err(unsupported_issue(
                        signals,
                        format!(
                            "required law `{}` must take a single `{entity_full}` parameter for TLA+ export",
                            decl.name
                        ),
                    ));
                }
                let empty_extra = BTreeMap::new();
                let ctx = ExprContext {
                    decl_name: &decl.name,
                    entity_param: &params[0].name,
                    field_to_var: &field_to_var,
                    extra_param_to_tla: &empty_extra,
                    exprs: law.exprs(),
                };
                let body_tla =
                    translate_expr(&ctx, *body).map_err(|msg| unsupported_issue(signals, msg))?;
                let inv_body = if let Some(g) = guard {
                    let g_tla =
                        translate_expr(&ctx, *g).map_err(|msg| unsupported_issue(signals, msg))?;
                    format!("({g_tla} => {body_tla})")
                } else {
                    body_tla
                };
                let tla_invariant = inv_tla_names
                    .get(&decl.name)
                    .cloned()
                    .unwrap_or_else(|| format!("Inv_{short_name}"));
                laws.push(LawSpec {
                    archsig_name: decl.name.clone(),
                    tla_invariant,
                    short_name,
                    tla_body: inv_body,
                });
            }
            Signature::View { .. } | Signature::Local { .. } | Signature::Relation { .. } => {}
            _ => {}
        }
    }

    if let Some(unused_param) = args
        .param_bounds
        .keys()
        .find(|k| !used_param_keys.contains(k.as_str()))
    {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "unused --param key `{unused_param}` does not match any Z parameter of `change` declarations in `{}`",
                args.reading
            ),
        ));
    }

    if actions.is_empty() {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "reading `{}` has no `change` declarations; at least one state transition action is required for TLA+ export",
                args.reading
            ),
        ));
    }

    let correspondence_kind = if bounded_var_count > 0 {
        "finite_model_bounded"
    } else {
        "exact_finite_domain"
    };
    assumptions.push("interleaving_semantics:single_action_per_step".to_owned());
    assumptions.push(format!("check_deadlock:{}", args.check_deadlock));

    // 7. `.tla`, `.cfg`, `tla-mapping.json` 生成と原子的公開
    let tla_text = render_tla_module(
        &module_name,
        &args.reading,
        &snapshot.id,
        &subject.id,
        &entity_full,
        correspondence_kind,
        &fields,
        &actions,
        &laws,
    );
    let cfg_text = render_tla_cfg(&laws, args.check_deadlock);

    let tla_file_name = format!("{module_name}.tla");
    let cfg_file_name = format!("{module_name}.cfg");
    let tla_path = args.out.join(&tla_file_name);
    let cfg_path = args.out.join(&cfg_file_name);
    let mapping_path = args.out.join("tla-mapping.json");

    let tla_digest = sha256_digest(tla_text.as_bytes());
    let cfg_digest = sha256_digest(cfg_text.as_bytes());

    let mapping_json = build_mapping_json(
        &module_name,
        &args.reading,
        &snapshot.id,
        &subject.id,
        &entity_full,
        source_origin_mode,
        correspondence_kind,
        bounded_var_count,
        law.model_digest(),
        archmap.model_digest(),
        &tla_digest,
        &cfg_digest,
        args.check_deadlock,
        &fields,
        &actions,
        &laws,
        &excluded_optional_laws,
        &assumptions,
    );
    let mapping_bytes = encode_pretty_json(&mapping_json, &mapping_path, signals)?;

    check_control(control, signals)?;
    publish_output_dir(
        &args.out,
        &[
            (&tla_file_name, tla_text.as_bytes()),
            (&cfg_file_name, cfg_text.as_bytes()),
            ("tla-mapping.json", mapping_bytes.as_bytes()),
        ],
        out_opts,
        signals,
    )?;

    let summary = Json::obj([
        ("format", Json::str(TLA_EXPORT_FORMAT)),
        ("semantics", Json::str(archsig_input::law::SEMANTICS)),
        ("module", Json::str(&module_name)),
        ("reading", Json::str(&args.reading)),
        ("snapshot", Json::str(&snapshot.id)),
        ("subject", Json::str(&subject.id)),
        ("entity", Json::str(&entity_full)),
        ("source_origin_mode", Json::str(source_origin_mode)),
        ("correspondence_kind", Json::str(correspondence_kind)),
        ("bounded_variable_count", Json::Nat(bounded_var_count)),
        (
            "assumptions",
            Json::Arr(assumptions.iter().map(Json::str).collect()),
        ),
        (
            "files",
            Json::obj([
                ("tla", Json::str(tla_path.to_string_lossy().into_owned())),
                ("cfg", Json::str(cfg_path.to_string_lossy().into_owned())),
                (
                    "mapping",
                    Json::str(mapping_path.to_string_lossy().into_owned()),
                ),
            ]),
        ),
        (
            "counts",
            Json::obj([
                ("variables", Json::Nat(fields.len() as u64)),
                ("actions", Json::Nat(actions.len() as u64)),
                ("invariants", Json::Nat(laws.len() as u64)),
                (
                    "excluded_optional_laws",
                    Json::Nat(excluded_optional_laws.len() as u64),
                ),
            ]),
        ),
    ]);

    Ok(CommandOutput {
        json: summary,
        exit_code: 0,
    })
}

/// 2 通りのキー（短名 / 完全名）から一意に境界を解決する。両方が同時指定された場合は矛盾・重複として拒否する。
fn resolve_unique_bound(
    map: &BTreeMap<String, IntBound>,
    primary_key: &str,
    secondary_key: &str,
    flag_name: &str,
    used_keys: &mut BTreeSet<String>,
) -> Result<IntBound, String> {
    let first = map.get(primary_key).copied();
    let second = if secondary_key != primary_key {
        map.get(secondary_key).copied()
    } else {
        None
    };
    match (first, second) {
        (Some(_), Some(_)) => Err(format!(
            "conflicting/duplicate {flag_name} entries specified for both `{primary_key}` and `{secondary_key}`"
        )),
        (Some(b), None) => {
            used_keys.insert(primary_key.to_owned());
            Ok(b)
        }
        (None, Some(b)) => {
            used_keys.insert(secondary_key.to_owned());
            Ok(b)
        }
        (None, None) => Err(format!(
            "missing explicit finite bound for `{primary_key}`: pass {flag_name} {primary_key}=MIN..MAX"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_unique_bound_rejects_short_and_full_conflict() {
        let map = BTreeMap::from([
            ("claimed".to_owned(), IntBound { min: 0, max: 2 }),
            (
                "ClaimModel.ClaimState.claimed".to_owned(),
                IntBound { min: 0, max: 10 },
            ),
        ]);
        let mut used = BTreeSet::new();
        let err = resolve_unique_bound(
            &map,
            "claimed",
            "ClaimModel.ClaimState.claimed",
            "--bound",
            &mut used,
        )
        .expect_err("short + full conflict must be rejected");
        assert!(err.contains("conflicting/duplicate"));
    }
}
