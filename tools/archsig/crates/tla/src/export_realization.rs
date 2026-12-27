//! Group E (E3 #3 — 定理 23.9 / 23.10): `archsig tla export --on <minimal-realization-handle>`
//!
//! 永続化された検証済み最小線形実現 $(x_0, \{A_o\}, C)$ から TLA+（`.tla` / `.cfg` / `tla-mapping.json`）を
//! 疎結合・fail-closed で直接導出する。

use crate::export::{TlaExportCtx, TlaExportRequest};
use crate::export_lower::translate_invariants;
use crate::ident::{allocate_tla_ident, is_valid_tla_module_name, sanitize_id};
use crate::render::{
    ActionSpec, FieldSpec, IntBound, MappingBuildInput, RenderMeta, ScalarKind, TlaOutcomeArgs,
    build_mapping_wire, finalize_tla_outcome, render_tla_cfg, render_tla_module,
};
use archsig_common::canonical::sha256_digest;
use archsig_common::fs as cfs;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::minimal_realization::{PersistedMinimalRealization, PersistedRealizationSort};
use archsig_ir::{
    ApplicabilityCheck, EvidenceDoc, InvariantRole, IrError, IrInvariant, IrResult, NextAction,
    ProofScopeKind, ResponseEnvelope, Verdict, WireJson, WireJsonExt,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_tla_export_from_realization(
    ctx: TlaExportCtx<'_>,
    req: &TlaExportRequest,
    mr: &PersistedMinimalRealization,
    handle_id: &str,
    limits_digest: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if mr.coeff_domain != "Z" {
        return Err(IrError::unsupported(
            "unsupported_coeff_domain",
            format!(
                "TLA+ export from minimal realization `{handle_id}` only supports integer domain `Z`, got `{}`",
                mr.coeff_domain
            ),
        ));
    }
    if !req.ops.is_empty()
        || !req.state_constraints.is_empty()
        || !req.eventually.is_empty()
        || req.fairness.is_some()
    {
        return Err(IrError::unsupported(
            "unsupported_projection_flag",
            "`tla export --on <minimal-realization-handle>` does not support `--op`, `--state-constraint`, `--eventually`, or `--fairness`",
        ));
    }
    let eff_subjects = req.effective_subjects();
    if eff_subjects.len() > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`tla export --on <minimal-realization-handle>` accepts at most one `--subject <Sort>`",
        ));
    }
    let sort_rec = select_sort(mr, eff_subjects.first().map(String::as_str))?;
    if sort_rec.state_dim == 0 || sort_rec.input_matrix.iter().any(Vec::is_empty) {
        return Err(IrError::invalid(
            "invalid_handle",
            format!(
                "minimal realization sort `{}` has empty state space or initial vector",
                sort_rec.sort
            ),
        ));
    }

    let module_name = req.module.clone().unwrap_or_else(|| {
        let base = if req.law_module.is_empty() {
            format!("Realization_{}", mr.trace_id)
        } else {
            format!("{}_{}", req.law_module, mr.trace_id)
        };
        sanitize_module_name(&base)
    });
    if !is_valid_tla_module_name(&module_name) {
        return Err(IrError::invalid(
            "invalid_tla_module",
            format!(
                "invalid TLA+ module name `{module_name}`: must match [A-Za-z][A-Za-z0-9_]* and avoid TLA+ reserved/stdlib identifiers"
            ),
        ));
    }

    let mut used_top_idents = BTreeSet::from([module_name.clone()]);
    let mut fields = Vec::with_capacity(sort_rec.state_dim);
    let mut field_to_var = BTreeMap::new();
    let mut bounded_var_count = 0u64;
    let mut assumptions = vec![format!(
        "minimal_realization_handle:{handle_id}:trace={}",
        mr.trace_id
    )];

    if !req.law_module.is_empty() && !law_module_exists_in_ir(ctx.ir, &req.law_module) {
        return Err(IrError::invalid(
            "unknown_law_module",
            format!("law module `{}` has no declarations in IR", req.law_module),
        ));
    }
    if let Some(cross_op) = mr.ops.iter().find(|o| o.src != o.dst) {
        return Err(IrError::unsupported(
            "unsupported_cross_sort_operation",
            format!(
                "minimal realization operation `{}` maps `{}` -> `{}`; TLA+ realization export supports single-sort endomorphisms only",
                cross_op.op, cross_op.src, cross_op.dst
            ),
        ));
    }
    if !req.param_bounds.is_empty() {
        return Err(IrError::unsupported(
            "unsupported_param",
            "`tla export --on <minimal-realization-handle>` does not accept `--param` (realized linear operations are parameterless)",
        ));
    }
    let mut used_bound_keys: BTreeSet<String> = BTreeSet::new();
    for (k, b) in &req.bounds {
        if b.min > b.max {
            return Err(IrError::invalid(
                "invalid_bound",
                format!("invalid `--bound {k}={}..{}`: min > max", b.min, b.max),
            ));
        }
    }

    for (row_idx, fname) in sort_rec.state_var_names.iter().enumerate() {
        let init_raw = sort_rec.input_matrix[row_idx][0].trim();
        let init_i64: i64 = init_raw.parse().map_err(|_| {
            IrError::unsupported(
                "unsupported_integer_literal",
                format!(
                    "minimal realization initial state `{fname}={init_raw}` exceeds TLA+ i64 range"
                ),
            )
        })?;
        let (matched_key, bound) = lookup_realization_bound_with_key(&req.bounds, &sort_rec.sort, fname)
            .ok_or_else(|| {
                IrError::invalid(
                    "missing_bound",
                    format!(
                        "integer coordinate `{}.{fname}` (init={init_i64}) requires explicit `--bound {fname}=MIN..MAX`",
                        sort_rec.sort
                    ),
                )
            })?;
        used_bound_keys.insert(matched_key);
        if init_i64 < bound.min || init_i64 > bound.max {
            return Err(IrError::invalid(
                "initial_state_out_of_bound",
                format!(
                    "initial value {init_i64} for `{fname}` lies outside `--bound {fname}={}..{}`",
                    bound.min, bound.max
                ),
            ));
        }
        let tla_var = allocate_tla_ident(fname, "v_", &mut used_top_idents);
        field_to_var.insert(fname.clone(), tla_var.clone());
        bounded_var_count += 1;
        assumptions.push(format!("bound:{fname}={}..{}", bound.min, bound.max));
        fields.push(FieldSpec {
            subject_id: String::new(),
            archsig_field: format!("{}.{fname}", sort_rec.sort),
            short_field: fname.clone(),
            tla_var,
            ty: ScalarKind::Z,
            init_tla: init_i64.to_string(),
            bound: Some(bound),
        });
    }
    for k in req.bounds.keys() {
        if !used_bound_keys.contains(k) {
            return Err(IrError::invalid(
                "unused_bound",
                format!(
                    "`--bound {k}=...` does not match any state coordinate of minimal realization sort `{}`",
                    sort_rec.sort
                ),
            ));
        }
    }

    let end_ops: Vec<_> = mr
        .ops
        .iter()
        .filter(|o| o.src == sort_rec.sort && o.dst == sort_rec.sort)
        .collect();
    if end_ops.is_empty() {
        return Err(IrError::invalid(
            "missing_operations",
            format!(
                "minimal realization `{handle_id}` has no endomorphism operations on sort `{}`",
                sort_rec.sort
            ),
        ));
    }

    let mut actions = Vec::with_capacity(end_ops.len());
    for op in &end_ops {
        let short_op = op.op.rsplit('.').next().unwrap_or(&op.op);
        let tla_action = allocate_tla_ident(
            &format!("Action_{short_op}"),
            "Action_",
            &mut used_top_idents,
        );
        let mut conjuncts = Vec::with_capacity(sort_rec.state_dim);
        for (row_idx, dst_field) in sort_rec.state_var_names.iter().enumerate() {
            let dst_var = &field_to_var[dst_field];
            let mut terms = Vec::new();
            for (col_idx, src_field) in sort_rec.state_var_names.iter().enumerate() {
                let coeff: i64 = op.matrix[row_idx][col_idx].trim().parse().map_err(|_| {
                    IrError::unsupported(
                        "unsupported_integer_literal",
                        format!(
                            "operation `{}` matrix entry `{}` exceeds TLA+ i64 range",
                            op.op, op.matrix[row_idx][col_idx]
                        ),
                    )
                })?;
                if coeff == 0 {
                    continue;
                }
                let src_var = &field_to_var[src_field];
                if coeff == 1 {
                    terms.push(src_var.clone());
                } else if coeff == -1 {
                    terms.push(format!("(-({src_var}))"));
                } else {
                    terms.push(format!("(({coeff}) * {src_var})"));
                }
            }
            let rhs = if terms.is_empty() {
                "0".to_owned()
            } else {
                terms.join(" + ")
            };
            conjuncts.push(format!("    /\\ {dst_var}' = {rhs}"));
        }
        let archsig_op = if op.op.contains('.') {
            op.op.clone()
        } else {
            let mod_prefix = if req.law_module.is_empty() {
                format!("Realization_{}", sanitize_id(&mr.trace_id))
            } else {
                req.law_module.clone()
            };
            format!("{mod_prefix}.{short_op}")
        };
        actions.push(ActionSpec {
            archsig_operation: archsig_op,
            short_name: short_op.to_owned(),
            tla_action,
            tla_body: conjuncts.join("\n"),
        });
    }

    let snap_label = format!("realization_{}", mr.trace_id);
    let subj_label = format!(
        "realization_{}",
        sort_rec.sort.rsplit('.').next().unwrap_or(&sort_rec.sort)
    );

    // `--law-module` が指定されている場合は実在性＋必須不変条件の完全射影可能性を fail-closed 検証する
    let mut used_views = BTreeSet::new();
    let mut opt_inv_names = Vec::new();
    let invariants = if !req.law_module.is_empty() {
        let has_any_decl = law_module_exists_in_ir(ctx.ir, &req.law_module);
        if !has_any_decl {
            return Err(IrError::invalid(
                "unknown_law_module",
                format!("law module `{}` has no declarations in IR", req.law_module),
            ));
        }
        let entity_full = resolve_ir_entity_qname(ctx.ir, &sort_rec.sort)
            .unwrap_or_else(|| sort_rec.sort.clone());
        let mut req_invs: Vec<&IrInvariant> = Vec::new();
        for inv in ctx.ir.constraint_system.invariants.values() {
            if inv.module != req.law_module {
                continue;
            }
            let targets_ent = inv.entity_params.len() == 1
                && inv.scalar_params.is_empty()
                && inv.entity_params[0].1.target_qname() == Some(entity_full.as_str());
            if inv.role == InvariantRole::Required {
                if !targets_ent {
                    return Err(IrError::unsupported(
                        "unsupported_invariant",
                        format!(
                            "required invariant `{}` in law module `{}` cannot be projected onto single-sort realization `{}` (must be single-entity, parameterless, and target `{}`)",
                            inv.qname, req.law_module, sort_rec.sort, entity_full
                        ),
                    ));
                }
                req_invs.push(inv);
            } else if targets_ent {
                opt_inv_names.push(inv.qname.clone());
            }
        }
        let mut inv_tla_names = BTreeMap::new();
        for inv in &req_invs {
            let tla =
                allocate_tla_ident(&format!("Inv_{}", inv.name), "Inv_", &mut used_top_idents);
            inv_tla_names.insert(inv.qname.clone(), tla);
        }
        let subjects_by_entity = BTreeMap::from([(entity_full, vec![subj_label.clone()])]);
        let subj_field_to_var: BTreeMap<(String, String), String> = field_to_var
            .iter()
            .map(|(f, v)| ((subj_label.clone(), f.clone()), v.clone()))
            .collect();
        translate_invariants(
            ctx.ir,
            &req_invs,
            &subjects_by_entity,
            &subj_field_to_var,
            &inv_tla_names,
            &used_top_idents,
            &mut used_views,
        )?
    } else {
        Vec::new()
    };

    let correspondence_kind = "finite_model_bounded";
    assumptions.push("interleaving_semantics:single_action_per_step".to_owned());
    assumptions.push(format!("check_deadlock:{}", req.check_deadlock));

    let law_model_digest = sha256_digest(mr.to_wire_json().canonical().as_bytes());
    let archmap_model_digest = sha256_digest(handle_id.as_bytes());

    let synth_law_module = format!("Realization_{}", sanitize_id(&mr.trace_id));
    if req.law_module.is_empty() {
        assumptions.push("realization_law_module:synthetic".to_owned());
    }
    let meta = RenderMeta {
        module: &module_name,
        law_module: if req.law_module.is_empty() {
            synth_law_module.as_str()
        } else {
            req.law_module.as_str()
        },
        snapshot: &snap_label,
        subject: &subj_label,
        subjects: &[],
        source_handle: req.on_handle.as_deref(),
        entity: &sort_rec.sort,
        source_origin_mode: "proposed",
        correspondence_kind,
        bounded_variable_count: bounded_var_count,
        check_deadlock: req.check_deadlock,
        fairness: None,
        law_model_digest: &law_model_digest,
        archmap_model_digest: &archmap_model_digest,
    };

    let raw_tla_text = render_tla_module(&meta, &fields, &actions, &invariants);
    let cfg_text = render_tla_cfg(&invariants, req.check_deadlock);
    let cfg_digest = sha256_digest(cfg_text.as_bytes());
    let empty_param_bounds = BTreeMap::new();
    let pre_mapping_wire = build_mapping_wire(MappingBuildInput {
        meta: &meta,
        tla_digest: "",
        cfg_digest: &cfg_digest,
        fields: &fields,
        actions: &actions,
        invs: &invariants,
        state_constraints: &[],
        properties: &[],
        selected_ops: &[],
        param_bounds: &empty_param_bounds,
        excluded_optional_invariants: &opt_inv_names,
        assumptions: &assumptions,
    });
    let meta_digest = crate::mapping::compute_mapping_metadata_digest_from_wire(&pre_mapping_wire)?;
    let tla_text = crate::mapping::embed_mapping_digest_in_tla(&raw_tla_text, &meta_digest);
    let tla_digest = sha256_digest(tla_text.as_bytes());
    let mapping_wire = build_mapping_wire(MappingBuildInput {
        meta: &meta,
        tla_digest: &tla_digest,
        cfg_digest: &cfg_digest,
        fields: &fields,
        actions: &actions,
        invs: &invariants,
        state_constraints: &[],
        properties: &[],
        selected_ops: &[],
        param_bounds: &empty_param_bounds,
        excluded_optional_invariants: &opt_inv_names,
        assumptions: &assumptions,
    });
    let mapping_text = mapping_wire.to_pretty_json();

    let tla_file_name = format!("{module_name}.tla");
    let cfg_file_name = format!("{module_name}.cfg");
    cfs::publish_output_dir(
        &req.out_dir,
        &[
            (&tla_file_name, tla_text.as_bytes()),
            (&cfg_file_name, cfg_text.as_bytes()),
            ("tla-mapping.json", mapping_text.as_bytes()),
        ],
        req.out_opts,
    )
    .map_err(fs_err_to_ir)?;

    let tla_full_path = req.out_dir.join(&tla_file_name);
    let mapping_path = req.out_dir.join("tla-mapping.json");
    let log_path = req.out_dir.join("tlc.log");
    let map_flag = match &req.target_map_path {
        Some(mp) => format!(" --map {mp}"),
        None => " --map <TARGET.archmap>".to_owned(),
    };
    let canon_args = req.canonical_args(&snap_label, &subj_label, &module_name);
    let mut certs = BTreeMap::new();
    certs.insert("tla_export".to_owned(), mapping_wire);
    certs.insert(
        "minimal_realization_source".to_owned(),
        WireJson::obj([
            ("handle", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("sort", WireJson::Str(sort_rec.sort.clone())),
            ("state_dim", WireJson::Nat(sort_rec.state_dim as u64)),
        ]),
    );

    finalize_tla_outcome(TlaOutcomeArgs {
        ir: Some(ctx.ir),
        handle_command: "tla-export",
        display_command: "tla export",
        ir_digest: &ctx.ir.ir_digest,
        limits_digest,
        canonical_args: &canon_args,
        state_dir: ctx.state_dir,
        no_fsync: req.out_opts.no_fsync,
        source_freshness: ctx.source_freshness,
        verdict: Verdict::Established,
        interrupt_kind: None,
        summary: format!(
            "exported TLA+ module `{module_name}` from minimal realization `{handle_id}` ({} variables, {} actions, {} invariants)",
            fields.len(),
            actions.len(),
            invariants.len()
        ),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: vec![NextAction::RunTla {
            command: format!(
                "{{ tlc {} > {} || true; }} && archsig tla ingest --mapping {} --tlc-log {}{map_flag} --snapshot tla_{module_name}",
                tla_full_path.display(),
                log_path.display(),
                mapping_path.display(),
                log_path.display()
            ),
            reason: "run TLC on minimal-realization TLA+ spec and ingest results via `archsig tla ingest`"
                .to_owned(),
        }],
        scope_kind: ProofScopeKind::BoundedModelCheck,
        applicability_satisfied: true,
        bounded: true,
        reevaluation_verified: true,
        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
        caveat: format!(
            "TLA+ export derived from verified Hankel minimal realization `{handle_id}` (bounded_variables={bounded_var_count}); execute TLC before concluding state-space properties"
        ),
        applicability_checks: vec![
            ApplicabilityCheck {
                name: "minimal_realization_verified".to_owned(),
                passed: mr.verified,
                detail: format!("trace={}, sort={}", mr.trace_id, sort_rec.sort),
            },
            ApplicabilityCheck {
                name: "tla_integer_bounds_declared".to_owned(),
                passed: true,
                detail: format!("bounded_variables={bounded_var_count}"),
            },
        ],
        certificates: certs,
        inputs_doc: WireJson::obj([
            ("on", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("module", WireJson::Str(module_name)),
            ("out_dir", WireJson::Str(req.out_dir.display().to_string())),
        ]),
    })
}

fn select_sort<'a>(
    mr: &'a PersistedMinimalRealization,
    hint: Option<&str>,
) -> IrResult<&'a PersistedRealizationSort> {
    if let Some(h) = hint {
        let matches: Vec<&PersistedRealizationSort> = if h.contains('.') {
            mr.sorts.iter().filter(|s| s.sort == h).collect()
        } else {
            let suffix = format!(".{h}");
            mr.sorts
                .iter()
                .filter(|s| s.sort == h || s.sort.ends_with(&suffix))
                .collect()
        };
        match matches.as_slice() {
            [only] => Ok(*only),
            [] => Err(IrError::usage(
                "unknown_subject",
                format!("sort `{h}` not found in minimal realization"),
            )),
            many => Err(IrError::usage(
                "ambiguous_subject",
                format!(
                    "sort `{h}` is ambiguous in minimal realization: matches [{}]; specify a qualified sort name",
                    many.iter()
                        .map(|s| s.sort.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
        }
    } else if mr.sorts.len() == 1 {
        Ok(&mr.sorts[0])
    } else {
        Err(IrError::usage(
            "ambiguous_subject",
            "minimal realization contains multiple sorts; pass `--subject <Sort>`",
        ))
    }
}

fn lookup_realization_bound_with_key(
    bounds: &BTreeMap<String, IntBound>,
    sort: &str,
    field: &str,
) -> Option<(String, IntBound)> {
    let short_sort = sort.rsplit('.').next().unwrap_or(sort);
    let k1 = format!("{sort}.{field}");
    if let Some(&b) = bounds.get(&k1) {
        return Some((k1, b));
    }
    let k2 = format!("{short_sort}.{field}");
    if let Some(&b) = bounds.get(&k2) {
        return Some((k2, b));
    }
    bounds.get(field).copied().map(|b| (field.to_owned(), b))
}

fn law_module_exists_in_ir(ir: &archsig_ir::UnifiedIr, law_module: &str) -> bool {
    ir.operation_system
        .operations
        .values()
        .any(|o| o.module == law_module)
        || ir
            .constraint_system
            .invariants
            .values()
            .any(|i| i.module == law_module)
        || ir
            .visibility_cover
            .views
            .values()
            .any(|v| v.module == law_module)
        || ir
            .change_model
            .changes
            .values()
            .any(|c| c.module == law_module)
        || ir
            .visibility_cover
            .exposes
            .values()
            .any(|e| e.module == law_module)
        || ir
            .correspondence_model
            .correspondences
            .values()
            .any(|c| c.module == law_module)
}

fn sanitize_module_name(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || !out.chars().next().is_some_and(|c| c.is_ascii_alphabetic()) {
        format!("M_{out}")
    } else {
        out
    }
}

fn resolve_ir_entity_qname(ir: &archsig_ir::UnifiedIr, sort_name: &str) -> Option<String> {
    if ir.object_model.entities.contains_key(sort_name) {
        return Some(sort_name.to_owned());
    }
    if sort_name.contains('.') {
        return None;
    }
    let suffix = format!(".{sort_name}");
    let matches: Vec<&String> = ir
        .object_model
        .entities
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    if matches.len() == 1 {
        Some(matches[0].clone())
    } else {
        None
    }
}
