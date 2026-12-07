//! `archsig tla export`: 統一 IR（`operation` / `invariant` / `--on <handle>#<idx>`）から
//! TLA+（`.tla` / `.cfg` / `tla-mapping.json`）への厳密 fail-closed 導出（`archsig_tla_bridge.md §2`）。

use crate::export_lower::{
    CollectFieldsInput, TranslateOpsInput, collect_export_fields, translate_invariants,
    translate_operations,
};
use crate::fs_atomic::{TlaOutOptions, publish_output_dir, validate_output_dir};
use crate::ident::{allocate_tla_ident, is_valid_tla_module_name};
use crate::render::{
    IntBound, MappingBuildInput, RenderMeta, TlaInterruptedArgs, TlaOutcomeArgs,
    build_mapping_wire, finalize_tla_interrupted, finalize_tla_outcome, render_tla_cfg,
    render_tla_module,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::model::{IrInvariant, IrOperation, IrSnapshot, IrValue};
use archsig_ir::store::{HandleRef, load_handle_checked};
use archsig_ir::{
    ApplicabilityCheck, EvidenceDoc, IrError, IrResult, NextAction, ProofScopeKind,
    ResponseEnvelope, SourceFreshness, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::archmap::OriginMode;
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::lock::digest_bytes;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy)]
pub struct TlaExportCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub state_dir: Option<&'a Path>,
    pub control: &'a Control,
    pub source_freshness: SourceFreshness,
}

#[derive(Clone, Debug)]
pub struct TlaExportRequest {
    pub law_module: String,
    pub snapshot: Option<String>,
    pub subject: Option<String>,
    pub on_handle: Option<String>,
    pub module: Option<String>,
    pub bounds: BTreeMap<String, IntBound>,
    pub param_bounds: BTreeMap<String, IntBound>,
    pub check_deadlock: bool,
    pub target_map_path: Option<String>,
    pub out_dir: PathBuf,
    pub out_opts: TlaOutOptions,
}

impl Default for TlaExportRequest {
    fn default() -> Self {
        Self {
            law_module: String::new(),
            snapshot: None,
            subject: None,
            on_handle: None,
            module: None,
            bounds: BTreeMap::new(),
            param_bounds: BTreeMap::new(),
            check_deadlock: true,
            target_map_path: None,
            out_dir: PathBuf::new(),
            out_opts: TlaOutOptions::default(),
        }
    }
}

impl TlaExportRequest {
    pub fn canonical_args(&self, snap_id: &str, subject_id: &str, module_name: &str) -> String {
        WireJson::obj([
            ("law_module", WireJson::Str(self.law_module.clone())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("subject", WireJson::Str(subject_id.to_owned())),
            (
                "on",
                self.on_handle
                    .as_ref()
                    .map_or(WireJson::Null, |h| WireJson::Str(h.clone())),
            ),
            ("module", WireJson::Str(module_name.to_owned())),
            (
                "bounds",
                WireJson::Obj(
                    self.bounds
                        .iter()
                        .map(|(k, b)| (k.clone(), WireJson::Str(format!("{}..{}", b.min, b.max))))
                        .collect(),
                ),
            ),
            (
                "param_bounds",
                WireJson::Obj(
                    self.param_bounds
                        .iter()
                        .map(|(k, b)| (k.clone(), WireJson::Str(format!("{}..{}", b.min, b.max))))
                        .collect(),
                ),
            ),
            ("check_deadlock", WireJson::Bool(self.check_deadlock)),
        ])
        .to_canonical_json_line()
    }
}

struct HandleOverlay {
    snapshot_id: Option<String>,
    raw_overrides: BTreeMap<(String, String), WireJson>,
}

pub fn run_tla_export(
    ctx: TlaExportCtx<'_>,
    req: &TlaExportRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    validate_output_dir(&req.out_dir, req.out_opts)?;
    let limits_digest = digest_bytes(ctx.ir.limits.to_json().canonical().as_bytes());
    let early_canon = req.canonical_args(
        req.snapshot.as_deref().unwrap_or(""),
        req.subject.as_deref().unwrap_or(""),
        req.module.as_deref().unwrap_or(""),
    );
    let early_inputs = WireJson::obj([
        ("law_module", WireJson::Str(req.law_module.clone())),
        ("out_dir", WireJson::Str(req.out_dir.display().to_string())),
    ]);
    if let Err(sig) = ctx.control.checkpoint(Checkpoint::Work) {
        return finalize_tla_interrupted(TlaInterruptedArgs {
            handle_command: "tla-export",
            display_command: "tla export",
            ir_digest: &ctx.ir.ir_digest,
            limits_digest: &limits_digest,
            canonical_args: &early_canon,
            state_dir: ctx.state_dir,
            no_fsync: req.out_opts.no_fsync,
            source_freshness: ctx.source_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    if req.on_handle.is_some() && req.snapshot.is_some() {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--on <handle>` with `--snapshot`",
        ));
    }

    let handle_ov = if let Some(raw_href) = &req.on_handle {
        let Some(sd) = ctx.state_dir else {
            return Err(IrError::usage(
                "missing_state_dir",
                "`--on <handle>` requires a persistent state directory",
            ));
        };
        let href = HandleRef::parse(raw_href)?;
        let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
        Some(decode_handle_overlay(&loaded, &href)?)
    } else {
        None
    };

    let (ops, req_invs, opt_inv_names, has_any_decl) =
        collect_law_module_decls(ctx.ir, &req.law_module);
    if !has_any_decl {
        return Err(IrError::invalid(
            "unknown_law_module",
            format!("law module `{}` has no declarations in IR", req.law_module),
        ));
    }
    if ops.is_empty() {
        return Err(IrError::invalid(
            "missing_operations",
            format!(
                "law module `{}` has no `operation` declarations for TLA+ export",
                req.law_module
            ),
        ));
    }

    let entity_full = resolve_target_entity(&req.law_module, &ops, &req_invs)?;
    let snap = resolve_snapshot(
        ctx.ir,
        req.snapshot.as_deref(),
        handle_ov.as_ref().and_then(|o| o.snapshot_id.as_deref()),
    )?;
    let subject = resolve_subject(snap, &entity_full, req.subject.as_deref())?;
    let decoded_overrides = handle_ov
        .as_ref()
        .map(|ov| decode_subject_overrides(ov, &subject.id))
        .transpose()?;

    let module_name = req
        .module
        .clone()
        .unwrap_or_else(|| format!("{}_{}", req.law_module, snap.id));
    if !is_valid_tla_module_name(&module_name) {
        return Err(IrError::invalid(
            "invalid_tla_module",
            format!(
                "invalid TLA+ module name `{module_name}`: must match [A-Za-z][A-Za-z0-9_]* and avoid TLA+ reserved/stdlib identifiers"
            ),
        ));
    }

    let mut used_top_idents = BTreeSet::from([module_name.clone()]);
    let mut bounded_var_count = 0u64;
    let mut assumptions = Vec::new();
    let (fields, field_to_var) = collect_export_fields(
        CollectFieldsInput {
            ir: ctx.ir,
            snap,
            subject,
            entity_full: &entity_full,
            overrides: decoded_overrides.as_ref(),
            req,
        },
        &mut used_top_idents,
        &mut bounded_var_count,
        &mut assumptions,
    )?;

    if let Err(sig) = ctx.control.checkpoint(Checkpoint::Work) {
        return finalize_tla_interrupted(TlaInterruptedArgs {
            handle_command: "tla-export",
            display_command: "tla export",
            ir_digest: &ctx.ir.ir_digest,
            limits_digest: &limits_digest,
            canonical_args: &req.canonical_args(&snap.id, &subject.id, &module_name),
            state_dir: ctx.state_dir,
            no_fsync: req.out_opts.no_fsync,
            source_freshness: ctx.source_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    let mut op_tla_names = BTreeMap::new();
    for op in &ops {
        let tla = allocate_tla_ident(
            &format!("Action_{}", op.name),
            "Action_",
            &mut used_top_idents,
        );
        op_tla_names.insert(op.qname.clone(), tla);
    }
    let mut inv_tla_names = BTreeMap::new();
    for inv in &req_invs {
        let tla = allocate_tla_ident(&format!("Inv_{}", inv.name), "Inv_", &mut used_top_idents);
        inv_tla_names.insert(inv.qname.clone(), tla);
    }

    let all_vars: Vec<String> = fields.iter().map(|f| f.tla_var.clone()).collect();
    let mut used_views = BTreeSet::new();
    let actions = translate_operations(
        TranslateOpsInput {
            ir: ctx.ir,
            ops: &ops,
            entity_full: &entity_full,
            field_to_var: &field_to_var,
            all_vars: &all_vars,
            used_top_idents: &used_top_idents,
            op_tla_names: &op_tla_names,
            req,
        },
        &mut bounded_var_count,
        &mut assumptions,
        &mut used_views,
    )?;
    let invariants = translate_invariants(
        ctx.ir,
        &req_invs,
        &entity_full,
        &field_to_var,
        &inv_tla_names,
        &mut used_views,
    )?;

    let correspondence_kind = if bounded_var_count > 0 {
        "finite_model_bounded"
    } else {
        "exact_finite_domain"
    };
    assumptions.push("interleaving_semantics:single_action_per_step".to_owned());
    assumptions.push(format!("check_deadlock:{}", req.check_deadlock));

    let source_origin_mode = if handle_ov.is_some() && snap.mode == OriginMode::Observed {
        "proposed"
    } else {
        snap.mode.as_str()
    };

    let law_decls: Vec<&str> = ops
        .iter()
        .map(|o| o.qname.as_str())
        .chain(req_invs.iter().map(|i| i.qname.as_str()))
        .chain(used_views.iter().map(String::as_str))
        .collect();
    let law_model_digest = ctx.ir.subgraph_digest(&law_decls, &[]);
    let archmap_model_digest = ctx.ir.subgraph_digest(&[], &[snap.id.as_str()]);

    let meta = RenderMeta {
        module: &module_name,
        law_module: &req.law_module,
        snapshot: &snap.id,
        subject: &subject.id,
        source_handle: req.on_handle.as_deref(),
        entity: &entity_full,
        source_origin_mode,
        correspondence_kind,
        bounded_variable_count: bounded_var_count,
        check_deadlock: req.check_deadlock,
        law_model_digest: &law_model_digest,
        archmap_model_digest: &archmap_model_digest,
    };

    let tla_text = render_tla_module(&meta, &fields, &actions, &invariants);
    let cfg_text = render_tla_cfg(&invariants, req.check_deadlock);
    let tla_digest = digest_bytes(tla_text.as_bytes());
    let cfg_digest = digest_bytes(cfg_text.as_bytes());
    let mapping_wire = build_mapping_wire(MappingBuildInput {
        meta: &meta,
        tla_digest: &tla_digest,
        cfg_digest: &cfg_digest,
        fields: &fields,
        actions: &actions,
        invs: &invariants,
        excluded_optional_invariants: &opt_inv_names,
        assumptions: &assumptions,
    });
    let mapping_text = mapping_wire.to_pretty_json();

    let tla_file_name = format!("{module_name}.tla");
    let cfg_file_name = format!("{module_name}.cfg");
    publish_output_dir(
        &req.out_dir,
        &[
            (&tla_file_name, tla_text.as_bytes()),
            (&cfg_file_name, cfg_text.as_bytes()),
            ("tla-mapping.json", mapping_text.as_bytes()),
        ],
        req.out_opts,
    )?;

    let tla_full_path = req.out_dir.join(&tla_file_name);
    let mapping_path = req.out_dir.join("tla-mapping.json");
    let log_path = req.out_dir.join("tlc.log");
    let map_flag = match &req.target_map_path {
        Some(mp) => format!(" --map {mp}"),
        None => " --map <TARGET.archmap>".to_owned(),
    };
    let canon_args = req.canonical_args(&snap.id, &subject.id, &module_name);
    let mut certs = BTreeMap::new();
    certs.insert("tla_export".to_owned(), mapping_wire);
    let scope_kind = if bounded_var_count > 0 {
        ProofScopeKind::BoundedModelCheck
    } else {
        ProofScopeKind::ExactAlgebraicModel
    };

    finalize_tla_outcome(TlaOutcomeArgs {
        handle_command: "tla-export",
        display_command: "tla export",
        ir_digest: &ctx.ir.ir_digest,
        limits_digest: &limits_digest,
        canonical_args: &canon_args,
        state_dir: ctx.state_dir,
        no_fsync: req.out_opts.no_fsync,
        source_freshness: ctx.source_freshness,
        verdict: Verdict::Established,
        interrupt_kind: None,
        summary: format!(
            "exported TLA+ module `{module_name}` ({} variables, {} actions, {} invariants, {})",
            fields.len(),
            actions.len(),
            invariants.len(),
            correspondence_kind
        ),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: vec![NextAction::RunTla {
            command: format!(
                "tlc {} > {} && archsig tla ingest --mapping {} --tlc-log {}{map_flag} --snapshot tla_{module_name}",
                tla_full_path.display(),
                log_path.display(),
                mapping_path.display(),
                log_path.display()
            ),
            reason: "run TLC on exported spec and ingest results via `archsig tla ingest`"
                .to_owned(),
        }],
        scope_kind,
        applicability_satisfied: true,
        bounded: bounded_var_count > 0,
        reevaluation_verified: true,
        caveat: format!(
            "TLA+ export prepared ({correspondence_kind}, bounded_variables={bounded_var_count}); execute TLC and ingest log before concluding state-space properties"
        ),
        applicability_checks: vec![
            ApplicabilityCheck {
                name: "scalar_z_bool_subset".to_owned(),
                passed: true,
                detail: format!("entity `{entity_full}` translated over Z/Bool subset"),
            },
            ApplicabilityCheck {
                name: "explicit_finite_bounds".to_owned(),
                passed: true,
                detail: format!("bounded_variable_count={bounded_var_count}"),
            },
        ],
        certificates: certs,
        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
        inputs_doc: WireJson::obj([
            ("law_module", WireJson::Str(req.law_module.clone())),
            ("snapshot", WireJson::Str(snap.id.clone())),
            ("subject", WireJson::Str(subject.id.clone())),
            ("module", WireJson::Str(module_name)),
            ("out_dir", WireJson::Str(req.out_dir.display().to_string())),
        ]),
    })
}

fn decode_handle_overlay(
    loaded: &archsig_ir::store::LoadedHandle,
    href: &HandleRef,
) -> IrResult<HandleOverlay> {
    let idx = href.candidate_index.unwrap_or(0);
    let cand = loaded.stored.envelope.candidates.get(idx).ok_or_else(|| {
        IrError::usage(
            "out_of_range_candidate",
            format!("candidate #{idx} not present in `{}`", href.handle),
        )
    })?;
    let mut ov = HandleOverlay {
        snapshot_id: None,
        raw_overrides: BTreeMap::new(),
    };
    let WireJson::Obj(map) = &cand.payload else {
        return Ok(ov);
    };
    if let Some(WireJson::Str(sid)) = map.get("snapshot") {
        ov.snapshot_id = Some(sid.clone());
    }
    if let Some(WireJson::Arr(items)) = map.get("assignments") {
        for item in items {
            let obj = item.as_obj("CandidateEntry.assignments[]")?;
            let subject = obj
                .get("subject")
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `subject`"))?
                .as_str("subject")?
                .to_owned();
            let field = obj
                .get("field")
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `field`"))?
                .as_str("field")?
                .to_owned();
            let raw_val = obj
                .get("value")
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `value`"))?;
            ov.raw_overrides.insert((subject, field), raw_val.clone());
        }
    }
    Ok(ov)
}

fn decode_subject_overrides(
    ov: &HandleOverlay,
    target_subject: &str,
) -> IrResult<BTreeMap<(String, String), IrValue>> {
    let mut decoded = BTreeMap::new();
    for ((sub, field), raw_val) in &ov.raw_overrides {
        if sub == target_subject {
            decoded.insert(
                (sub.clone(), field.clone()),
                decode_scalar_wire_value(raw_val)?,
            );
        }
    }
    Ok(decoded)
}

fn decode_scalar_wire_value(v: &WireJson) -> IrResult<IrValue> {
    let obj = v.as_obj("IrValue")?;
    let kind = obj
        .get("kind")
        .ok_or_else(|| IrError::invalid("invalid_handle", "IrValue missing `kind`"))?
        .as_str("IrValue.kind")?;
    match kind {
        "missing" => Ok(IrValue::Missing),
        "bool" => Ok(IrValue::Bool(
            obj.get("v")
                .ok_or_else(|| IrError::invalid("invalid_handle", "bool IrValue missing `v`"))?
                .as_bool("IrValue.v")?,
        )),
        "z" => {
            let raw = obj
                .get("v")
                .ok_or_else(|| IrError::invalid("invalid_handle", "z IrValue missing `v`"))?
                .as_str("IrValue.v")?;
            let n = raw.parse::<BigInt>().map_err(|_| {
                IrError::invalid("invalid_handle", format!("invalid Z value `{raw}`"))
            })?;
            Ok(IrValue::Int(n))
        }
        "ctor" => {
            let path_raw = obj
                .get("path")
                .ok_or_else(|| IrError::invalid("invalid_handle", "ctor IrValue missing `path`"))?
                .as_str("IrValue.path")?;
            let args = obj
                .get("args")
                .and_then(|v| match v {
                    WireJson::Arr(a) => Some(a.as_slice()),
                    _ => None,
                })
                .unwrap_or(&[]);
            if !args.is_empty() {
                return Err(IrError::unsupported(
                    "unsupported_handle_value",
                    "non-nullary constructor candidate value is unsupported in TLA+ export",
                ));
            }
            Ok(IrValue::Ctor {
                path: path_raw.to_owned(),
                args: Vec::new(),
            })
        }
        other => Err(IrError::unsupported(
            "unsupported_handle_value",
            format!("unsupported candidate value kind `{other}` for TLA+ export"),
        )),
    }
}

fn collect_law_module_decls<'a>(
    ir: &'a UnifiedIr,
    law_module: &str,
) -> (
    Vec<&'a IrOperation>,
    Vec<&'a IrInvariant>,
    Vec<String>,
    bool,
) {
    let ops: Vec<&IrOperation> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.module == law_module)
        .collect();
    let mut req_invs = Vec::new();
    let mut opt_names = Vec::new();
    for inv in ir.constraint_system.invariants.values() {
        if inv.module == law_module {
            match inv.role {
                InvariantRole::Required => req_invs.push(inv),
                InvariantRole::Optional => opt_names.push(inv.qname.clone()),
            }
        }
    }
    let has_other = ir
        .visibility_cover
        .views
        .values()
        .any(|v| v.module == law_module)
        || ir
            .visibility_cover
            .exposes
            .values()
            .any(|e| e.module == law_module)
        || ir
            .change_model
            .changes
            .values()
            .any(|c| c.module == law_module)
        || ir
            .correspondence_model
            .correspondences
            .values()
            .any(|c| c.module == law_module)
        || ir
            .correspondence_model
            .migrations
            .values()
            .any(|m| m.module == law_module);
    let any = !ops.is_empty() || !req_invs.is_empty() || !opt_names.is_empty() || has_other;
    (ops, req_invs, opt_names, any)
}

fn resolve_target_entity(
    law_module: &str,
    ops: &[&IrOperation],
    req_invs: &[&IrInvariant],
) -> IrResult<String> {
    let mut entities = BTreeSet::new();
    for op in ops {
        let Some((_, first_ty)) = op.params.first() else {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` has no parameters", op.qname),
            ));
        };
        let ResolvedType::Entity(ent) = first_ty else {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` first parameter must be an entity", op.qname),
            ));
        };
        entities.insert(ent.clone());
    }
    for inv in req_invs {
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                format!(
                    "required invariant `{}` must take a single entity parameter for TLA+ export",
                    inv.qname
                ),
            ));
        }
        let ResolvedType::Entity(ent) = &inv.entity_params[0].1 else {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                format!(
                    "required invariant `{}` parameter must be an entity",
                    inv.qname
                ),
            ));
        };
        entities.insert(ent.clone());
    }
    if entities.len() != 1 {
        return Err(IrError::unsupported(
            "ambiguous_target_entity",
            format!(
                "law module `{law_module}` must target exactly one entity type for TLA+ export (found {})",
                entities.len()
            ),
        ));
    }
    entities
        .into_iter()
        .next()
        .ok_or_else(|| IrError::unsupported("missing_target_entity", "no target entity found"))
}

fn resolve_snapshot<'a>(
    ir: &'a UnifiedIr,
    explicit: Option<&str>,
    overlay_snap: Option<&str>,
) -> IrResult<&'a IrSnapshot> {
    let sid = if let Some(s) = explicit.or(overlay_snap) {
        s.to_owned()
    } else {
        match &ir.object_model.default_snapshot {
            DefaultSnapshotResolution::Unique(id) => id.clone(),
            DefaultSnapshotResolution::Ambiguous(ids) => {
                return Err(IrError::usage(
                    "ambiguous_default_snapshot",
                    format!(
                        "multiple maximal snapshots exist ({}); pass `--snapshot` explicitly",
                        ids.join(", ")
                    ),
                ));
            }
            DefaultSnapshotResolution::None => {
                return Err(IrError::usage(
                    "missing_snapshot",
                    "no snapshots available in archmap",
                ));
            }
        }
    };
    ir.object_model
        .snapshots
        .get(&sid)
        .ok_or_else(|| IrError::invalid("unknown_snapshot", format!("snapshot `{sid}` not found")))
}

fn resolve_subject<'a>(
    snap: &'a IrSnapshot,
    entity_full: &str,
    explicit: Option<&str>,
) -> IrResult<&'a archsig_ir::model::IrSubject> {
    if let Some(sub_id) = explicit {
        let s = snap.subjects.get(sub_id).ok_or_else(|| {
            IrError::invalid(
                "unknown_subject",
                format!("subject `{sub_id}` not found in snapshot `{}`", snap.id),
            )
        })?;
        if s.type_qname != entity_full {
            return Err(IrError::invalid(
                "subject_type_mismatch",
                format!(
                    "subject `{sub_id}` has type `{}` (expected `{entity_full}`)",
                    s.type_qname
                ),
            ));
        }
        return Ok(s);
    }
    let matching: Vec<_> = snap
        .subjects
        .values()
        .filter(|s| s.type_qname == entity_full)
        .collect();
    if matching.len() == 1 {
        Ok(matching[0])
    } else {
        Err(IrError::invalid(
            "ambiguous_subject",
            format!(
                "snapshot `{}` has {} subjects of `{entity_full}`; pass `--subject ID` explicitly",
                snap.id,
                matching.len()
            ),
        ))
    }
}
