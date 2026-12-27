//! `archsig tla export`: 統一 IR（`operation` / `invariant` / `--on <handle>#<idx>`）から
//! TLA+（`.tla` / `.cfg` / `tla-mapping.json`）への厳密 fail-closed 導出（`archsig_tla_bridge.md §2`）。

use crate::TlaOutOptions;
use crate::export_lower::{
    CollectFieldsInput, TranslateOpsInput, collect_export_fields, translate_eventually_properties,
    translate_invariants, translate_operations, translate_state_constraints,
};
use crate::ident::{allocate_tla_ident, is_valid_tla_module_name};
use crate::mapping::parse_mapping_bytes;
use crate::render::{
    FairnessMode, IntBound, MappingBuildInput, RenderMeta, SubjectExportMeta, TlaInterruptedArgs,
    TlaOutcomeArgs, build_mapping_wire, finalize_tla_interrupted, finalize_tla_outcome,
    render_tla_cfg_ext, render_tla_module_ext,
};
use archsig_common::canonical::sha256_digest;
use archsig_common::control::{Checkpoint, Control};
use archsig_common::fs as cfs;
use archsig_common::limits::DEFAULT_MAX_FILE_BYTES;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::model::{IrInvariant, IrOperation, IrSnapshot, IrSubject, IrValue, IrView};
use archsig_ir::{
    ApplicabilityCheck, EvidenceDoc, InvariantRole, IrError, IrResult, NextAction, OriginMode,
    ProofScopeKind, ResponseEnvelope, SourceFreshness, UnifiedIr, Verdict, WireJson, WireJsonExt,
};
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::schema::ResolvedType;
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
    /// 単一主体指定（後方互換）。複数指定時は `subjects` を使用。
    pub subject: Option<String>,
    /// 複数エンティティ・複数主体並行インターリービング指定（`--subject w1 --subject w2`）。
    pub subjects: Vec<String>,
    pub on_handle: Option<String>,
    pub module: Option<String>,
    pub bounds: BTreeMap<String, IntBound>,
    pub param_bounds: BTreeMap<String, IntBound>,
    /// 対象 `operation` の絞り込み（`--op <OP>...`）。空なら全操作。
    pub ops: Vec<String>,
    /// 既存 `Bool` `view` からの状態空間制約射影（`--state-constraint <VIEW>...`）。
    pub state_constraints: Vec<String>,
    /// 既存 `Bool` `view` からの到達性・活性 `PROPERTIES` 射影（`--eventually <VIEW>...`）。
    pub eventually: Vec<String>,
    /// 活性射影時の公平性指定（`--fairness weak|strong|none`）。
    pub fairness: Option<FairnessMode>,
    /// 前回エクスポート設定を引き継ぐ `tla-mapping.json`（`--from-mapping <PATH>`）。
    pub from_mapping: Option<PathBuf>,
    /// `--check-deadlock` または `--no-check-deadlock` が CLI で明示指定されたか（`--from-mapping` 上書き判定用）。
    pub check_deadlock_explicit: bool,
    pub check_deadlock: bool,
    pub max_file_bytes: u64,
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
            subjects: Vec::new(),
            on_handle: None,
            module: None,
            bounds: BTreeMap::new(),
            param_bounds: BTreeMap::new(),
            ops: Vec::new(),
            state_constraints: Vec::new(),
            eventually: Vec::new(),
            fairness: None,
            from_mapping: None,
            check_deadlock_explicit: false,
            check_deadlock: true,
            max_file_bytes: 0,
            target_map_path: None,
            out_dir: PathBuf::new(),
            out_opts: TlaOutOptions::default(),
        }
    }
}

impl TlaExportRequest {
    pub fn effective_subjects(&self) -> Vec<String> {
        let mut out = self.subjects.clone();
        if let Some(s) = &self.subject
            && !out.iter().any(|x| x == s)
        {
            out.push(s.clone());
        }
        out
    }

    pub fn canonical_args(&self, snap_id: &str, subject_id: &str, module_name: &str) -> String {
        let mut obj = BTreeMap::from([
            (
                "law_module".to_owned(),
                WireJson::Str(self.law_module.clone()),
            ),
            ("snapshot".to_owned(), WireJson::Str(snap_id.to_owned())),
            ("subject".to_owned(), WireJson::Str(subject_id.to_owned())),
            (
                "on".to_owned(),
                self.on_handle
                    .as_ref()
                    .map_or(WireJson::Null, |h| WireJson::Str(h.clone())),
            ),
            ("module".to_owned(), WireJson::Str(module_name.to_owned())),
            (
                "bounds".to_owned(),
                WireJson::Obj(
                    self.bounds
                        .iter()
                        .map(|(k, b)| (k.clone(), WireJson::Str(format!("{}..{}", b.min, b.max))))
                        .collect(),
                ),
            ),
            (
                "param_bounds".to_owned(),
                WireJson::Obj(
                    self.param_bounds
                        .iter()
                        .map(|(k, b)| (k.clone(), WireJson::Str(format!("{}..{}", b.min, b.max))))
                        .collect(),
                ),
            ),
            (
                "check_deadlock".to_owned(),
                WireJson::Bool(self.check_deadlock),
            ),
        ]);
        let eff_subjs = self.effective_subjects();
        if eff_subjs.len() > 1 {
            obj.insert(
                "subjects".to_owned(),
                WireJson::Arr(eff_subjs.into_iter().map(WireJson::Str).collect()),
            );
        }
        if !self.ops.is_empty() {
            obj.insert(
                "ops".to_owned(),
                WireJson::Arr(self.ops.iter().cloned().map(WireJson::Str).collect()),
            );
        }
        if !self.state_constraints.is_empty() {
            obj.insert(
                "state_constraints".to_owned(),
                WireJson::Arr(
                    self.state_constraints
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            );
        }
        if !self.eventually.is_empty() {
            obj.insert(
                "eventually".to_owned(),
                WireJson::Arr(self.eventually.iter().cloned().map(WireJson::Str).collect()),
            );
        }
        if let Some(fair) = self.fairness {
            obj.insert(
                "fairness".to_owned(),
                WireJson::Str(fair.as_str().to_owned()),
            );
        }
        WireJson::Obj(obj.into()).to_canonical_json_line()
    }
}

use archsig_ir::overlay::{extract_handle_assignments, extract_subject_overlay_filtered};

fn resolve_request_with_from_mapping(
    req: &TlaExportRequest,
    max_file_bytes: u64,
) -> IrResult<TlaExportRequest> {
    let Some(mapping_path) = &req.from_mapping else {
        return Ok(req.clone());
    };
    let limit = if max_file_bytes == 0 {
        DEFAULT_MAX_FILE_BYTES
    } else {
        max_file_bytes
    };
    let bytes = cfs::read_bounded_no_symlink(mapping_path, limit).map_err(|e| match e.kind {
        cfs::FsErrorKind::NotRegularFile => IrError::invalid(
            "invalid_input_file",
            format!("`{}` is not a regular file", mapping_path.display()),
        ),
        _ => fs_err_to_ir(e),
    })?;
    let parsed = parse_mapping_bytes(&bytes)?;

    let is_minimal_realization = parsed
        .assumptions
        .iter()
        .any(|a| a.starts_with("minimal_realization_handle:"));
    let is_synthetic_law_module = parsed
        .assumptions
        .iter()
        .any(|a| a == "realization_law_module:synthetic");

    let mut merged = req.clone();
    if merged.law_module.trim().is_empty() && !(is_minimal_realization && is_synthetic_law_module) {
        merged.law_module = parsed.law_module.clone();
    }
    if merged.on_handle.is_none() && merged.snapshot.is_none() {
        if let Some(h) = &parsed.source_handle {
            merged.on_handle = Some(h.clone());
        } else {
            merged.snapshot = Some(parsed.snapshot.clone());
        }
    }
    let cli_overrode_subjects = !req.effective_subjects().is_empty();
    if !cli_overrode_subjects {
        if is_minimal_realization {
            merged.subject = Some(parsed.entity.clone());
        } else if parsed.subjects.len() > 1 {
            merged.subjects = parsed.subjects.iter().map(|s| s.subject.clone()).collect();
        } else {
            merged.subject = Some(parsed.subject.clone());
        }
    }
    if merged.module.is_none() {
        merged.module = Some(parsed.module.clone());
    }
    if !merged.check_deadlock_explicit {
        merged.check_deadlock = parsed.check_deadlock;
    }
    let cli_overrode_ops = !req.ops.is_empty();
    if !cli_overrode_ops && !parsed.selected_ops.is_empty() {
        merged.ops = parsed.selected_ops.clone();
    }
    let law_module_overridden =
        !req.law_module.trim().is_empty() && parsed.law_module != merged.law_module;
    let requalify_view = |raw: &str| -> String {
        if !law_module_overridden {
            return raw.to_owned();
        }
        let short = raw.rsplit_once('.').map_or(raw, |(_, name)| name);
        format!("{}.{short}", merged.law_module)
    };
    if merged.state_constraints.is_empty() && !parsed.state_constraints.is_empty() {
        merged.state_constraints = parsed
            .state_constraints
            .iter()
            .map(|v| requalify_view(v))
            .collect();
    }
    if merged.eventually.is_empty() && !parsed.prop_to_view.is_empty() {
        merged.eventually = parsed
            .prop_to_view
            .values()
            .map(|v| requalify_view(v))
            .collect();
    }
    if merged.fairness.is_none() && !merged.eventually.is_empty() {
        merged.fairness = parsed.fairness;
    }

    // 変数境界を引き継ぎ（通常マッピングは常に主体修飾キー `{subject}.{field}` を用いて別エンティティへの漏れを防ぐ）
    let target_subjects_vec = merged.effective_subjects();
    let target_subjects: BTreeSet<&str> = target_subjects_vec.iter().map(String::as_str).collect();
    let cli_bounds = req.bounds.clone();
    let mut inherited_bounds = BTreeMap::new();
    for mv in &parsed.variables {
        let Some(b) = mv.bound else {
            continue;
        };
        if cli_overrode_subjects
            && !is_minimal_realization
            && !target_subjects.contains(mv.subject.as_str())
        {
            continue;
        }
        let entity_full = mv
            .archsig_field
            .rsplit_once('.')
            .map(|(e, _)| e)
            .unwrap_or(&parsed.entity);
        let entity_short = entity_full.rsplit('.').next().unwrap_or(entity_full);
        let subj_key = format!("{}.{}", mv.subject, mv.short_field);
        let short_ent_key = format!("{entity_short}.{}", mv.short_field);
        let overridden = cli_bounds.contains_key(&subj_key)
            || cli_bounds.contains_key(&mv.archsig_field)
            || cli_bounds.contains_key(&short_ent_key)
            || cli_bounds.contains_key(&mv.short_field);
        if !overridden {
            let key = if is_minimal_realization {
                mv.short_field.clone()
            } else {
                subj_key
            };
            inherited_bounds.insert(key, b);
        }
    }
    for (k, b) in cli_bounds {
        inherited_bounds.insert(k, b);
    }
    merged.bounds = inherited_bounds;

    // パラメータ境界を引き継ぎ（CLI 上書き優先; --op を明示絞り込みした場合は対象外操作の引き継ぎを除外）
    let mut inherited_params = BTreeMap::new();
    for (k, b) in &parsed.param_bounds {
        if cli_overrode_ops {
            let op_part = k.rsplit_once('.').map(|(o, _)| o).unwrap_or("");
            let op_short = op_part.rsplit('.').next().unwrap_or(op_part);
            let keep = req.ops.iter().any(|sel| {
                let sel_short = sel.rsplit('.').next().unwrap_or(sel.as_str());
                sel == op_part || sel_short == op_short
            });
            if !keep {
                continue;
            }
        }
        inherited_params.insert(k.clone(), *b);
    }
    for (k, b) in &req.param_bounds {
        inherited_params.insert(k.clone(), *b);
    }
    merged.param_bounds = inherited_params;

    Ok(merged)
}

pub fn run_tla_export(
    ctx: TlaExportCtx<'_>,
    req_raw: &TlaExportRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    cfs::validate_output_dir(&req_raw.out_dir, req_raw.out_opts).map_err(fs_err_to_ir)?;
    let req_owned = resolve_request_with_from_mapping(req_raw, req_raw.max_file_bytes)?;
    let req = &req_owned;

    if req.fairness.is_some() && req.eventually.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--fairness` requires at least one `--eventually <VIEW>` temporal property",
        ));
    }

    let limits_digest = sha256_digest(ctx.ir.limits.to_json().canonical().as_bytes());
    let early_canon = req.canonical_args(
        req.snapshot.as_deref().unwrap_or(""),
        req.subject
            .as_deref()
            .or_else(|| req.subjects.first().map(String::as_str))
            .unwrap_or(""),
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
        let (href, loaded, mr_opt) =
            archsig_ir::load_minimal_realization_opt(sd, raw_href, &ctx.ir.ir_digest)?;
        if let Some(mr) = mr_opt {
            return crate::export_realization::run_tla_export_from_realization(
                ctx,
                req,
                &mr,
                &href.handle,
                &limits_digest,
            );
        }
        let ov = extract_handle_assignments(&loaded, &href)?;
        Some((href, ov))
    } else {
        None
    };

    if req.law_module.trim().is_empty() {
        return Err(IrError::usage(
            "missing_law_module",
            "`archsig tla export` requires `--law-module <Module>`",
        ));
    }

    let (all_ops, req_invs, opt_inv_names, has_any_decl) =
        collect_law_module_decls(ctx.ir, &req.law_module);
    if !has_any_decl {
        return Err(IrError::invalid(
            "unknown_law_module",
            format!("law module `{}` has no declarations in IR", req.law_module),
        ));
    }
    if all_ops.is_empty() {
        return Err(IrError::invalid(
            "missing_operations",
            format!(
                "law module `{}` has no `operation` declarations for TLA+ export",
                req.law_module
            ),
        ));
    }

    let (ops, selected_ops_names) = filter_selected_ops(&req.law_module, &all_ops, &req.ops)?;
    let constraint_views = resolve_projection_views(
        ctx.ir,
        &req.law_module,
        &req.state_constraints,
        "--state-constraint",
    )?;
    let eventually_views =
        resolve_projection_views(ctx.ir, &req.law_module, &req.eventually, "--eventually")?;

    let target_entities = resolve_target_entities(
        &req.law_module,
        &ops,
        &req_invs,
        &constraint_views,
        &eventually_views,
    )?;
    let snap = resolve_snapshot(
        ctx.ir,
        req.snapshot.as_deref(),
        handle_ov
            .as_ref()
            .and_then(|(_, o)| o.snapshot_id.as_deref()),
    )?;
    let explicit_subjects = collect_checked_explicit_subjects(req)?;
    let selected_subjects = resolve_subjects(snap, &target_entities, &explicit_subjects)?;

    let decoded_overrides = if let Some((href, ov)) = handle_ov.as_ref() {
        let mut combined = archsig_ir::SnapshotOverlay::for_snapshot(&snap.id);
        combined.source_handle = Some(href.handle.clone());
        for subj in &selected_subjects {
            let sub_ov = extract_subject_overlay_filtered(
                ov,
                href,
                &subj.id,
                &["missing", "bool", "z", "ctor", "none", "some"],
            )?;
            for ((sid, fname), entry) in sub_ov.override_iter() {
                if let Some(val) = entry.as_known() {
                    validate_handle_override_value(val)?;
                    combined.insert_known((sid.clone(), fname.clone()), val.clone());
                } else {
                    combined.insert_missing((sid.clone(), fname.clone()));
                }
            }
        }
        Some(combined)
    } else {
        None
    };

    let primary_subject = selected_subjects[0];
    let subject_metas: Vec<SubjectExportMeta> = selected_subjects
        .iter()
        .map(|s| SubjectExportMeta {
            subject: s.id.clone(),
            entity: s.type_qname.clone(),
        })
        .collect();
    let mut subjects_by_entity: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for s in &selected_subjects {
        subjects_by_entity
            .entry(s.type_qname.clone())
            .or_default()
            .push(s.id.clone());
    }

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
    let (fields, subj_field_to_var) = collect_export_fields(
        CollectFieldsInput {
            ir: ctx.ir,
            snap,
            subjects: &selected_subjects,
            ops: &ops,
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
            canonical_args: &req.canonical_args(&snap.id, &primary_subject.id, &module_name),
            state_dir: ctx.state_dir,
            no_fsync: req.out_opts.no_fsync,
            source_freshness: ctx.source_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    let mut inv_tla_names = BTreeMap::new();
    for inv in &req_invs {
        let tla = allocate_tla_ident(&format!("Inv_{}", inv.name), "Inv_", &mut used_top_idents);
        inv_tla_names.insert(inv.qname.clone(), tla);
    }
    let mut sc_tla_names = BTreeMap::new();
    for v in &constraint_views {
        let tla = allocate_tla_ident(
            &format!("StateConstraint_{}", v.name),
            "StateConstraint_",
            &mut used_top_idents,
        );
        sc_tla_names.insert(v.qname.clone(), tla);
    }
    let mut prop_tla_names = BTreeMap::new();
    for v in &eventually_views {
        let tla = allocate_tla_ident(&format!("Prop_{}", v.name), "Prop_", &mut used_top_idents);
        prop_tla_names.insert(v.qname.clone(), tla);
    }

    let all_vars: Vec<String> = fields.iter().map(|f| f.tla_var.clone()).collect();
    let mut used_views = BTreeSet::new();
    let actions = translate_operations(
        TranslateOpsInput {
            ir: ctx.ir,
            ops: &ops,
            subjects_by_entity: &subjects_by_entity,
            subj_field_to_var: &subj_field_to_var,
            all_vars: &all_vars,
            used_top_idents: &mut used_top_idents,
            req,
        },
        &mut bounded_var_count,
        &mut assumptions,
        &mut used_views,
    )?;
    let invariants = translate_invariants(
        ctx.ir,
        &req_invs,
        &subjects_by_entity,
        &subj_field_to_var,
        &inv_tla_names,
        &used_top_idents,
        &mut used_views,
    )?;
    let state_constraints = translate_state_constraints(
        ctx.ir,
        &constraint_views,
        &subjects_by_entity,
        &subj_field_to_var,
        &sc_tla_names,
        &used_top_idents,
        &mut used_views,
    )?;
    let properties = translate_eventually_properties(
        ctx.ir,
        &eventually_views,
        &subjects_by_entity,
        &subj_field_to_var,
        &prop_tla_names,
        &used_top_idents,
        &mut used_views,
    )?;

    let effective_fairness = if properties.is_empty() {
        None
    } else {
        Some(req.fairness.unwrap_or(FairnessMode::Weak))
    };

    let correspondence_kind = if bounded_var_count > 0 {
        "finite_model_bounded"
    } else {
        "exact_finite_domain"
    };
    assumptions.push("interleaving_semantics:single_action_per_step".to_owned());
    assumptions.push(format!("check_deadlock:{}", req.check_deadlock));
    if let Some(fair) = effective_fairness {
        assumptions.push(format!("fairness:{}", fair.as_str()));
    }
    for c in &state_constraints {
        assumptions.push(format!("state_constraint:{}", c.archsig_view));
    }

    let source_origin_mode = if handle_ov.is_some() && snap.mode == OriginMode::Observed {
        "proposed"
    } else {
        snap.mode.as_str()
    };

    let law_decls: Vec<&str> = ops
        .iter()
        .map(|o| o.qname.as_str())
        .chain(req_invs.iter().map(|i| i.qname.as_str()))
        .chain(state_constraints.iter().map(|c| c.archsig_view.as_str()))
        .chain(properties.iter().map(|p| p.archsig_view.as_str()))
        .collect();
    let law_model_digest = ctx.ir.law_model_digest(&req.law_module, &law_decls);
    let archmap_model_digest = ctx.ir.snapshot_model_digest(&snap.id);

    let meta = RenderMeta {
        module: &module_name,
        law_module: &req.law_module,
        snapshot: &snap.id,
        subject: &primary_subject.id,
        subjects: &subject_metas,
        source_handle: req.on_handle.as_deref(),
        entity: &primary_subject.type_qname,
        source_origin_mode,
        correspondence_kind,
        bounded_variable_count: bounded_var_count,
        check_deadlock: req.check_deadlock,
        fairness: effective_fairness,
        law_model_digest: &law_model_digest,
        archmap_model_digest: &archmap_model_digest,
    };

    let raw_tla_text = render_tla_module_ext(
        &meta,
        &fields,
        &actions,
        &invariants,
        &state_constraints,
        &properties,
    );
    let cfg_text = render_tla_cfg_ext(
        &invariants,
        &state_constraints,
        &properties,
        req.check_deadlock,
    );
    let cfg_digest = sha256_digest(cfg_text.as_bytes());
    let pre_mapping_wire = build_mapping_wire(MappingBuildInput {
        meta: &meta,
        tla_digest: "",
        cfg_digest: &cfg_digest,
        fields: &fields,
        actions: &actions,
        invs: &invariants,
        state_constraints: &state_constraints,
        properties: &properties,
        selected_ops: &selected_ops_names,
        param_bounds: &req.param_bounds,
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
        state_constraints: &state_constraints,
        properties: &properties,
        selected_ops: &selected_ops_names,
        param_bounds: &req.param_bounds,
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
    let canon_args = req.canonical_args(&snap.id, &primary_subject.id, &module_name);
    let mut certs = BTreeMap::new();
    certs.insert("tla_export".to_owned(), mapping_wire);
    let scope_kind = if bounded_var_count > 0 {
        ProofScopeKind::BoundedModelCheck
    } else {
        ProofScopeKind::ExactAlgebraicModel
    };

    let entities_desc = target_entities
        .iter()
        .cloned()
        .collect::<Vec<_>>()
        .join(", ");
    let summary = if properties.is_empty() {
        format!(
            "exported TLA+ module `{module_name}` ({} variables, {} actions, {} invariants, {})",
            fields.len(),
            actions.len(),
            invariants.len(),
            correspondence_kind
        )
    } else {
        format!(
            "exported TLA+ module `{module_name}` ({} variables, {} actions, {} invariants, {} properties, {})",
            fields.len(),
            actions.len(),
            invariants.len(),
            properties.len(),
            correspondence_kind
        )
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
        summary,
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
                detail: format!(
                    "entities [{entities_desc}] translated over Z/Bool/enum/Option subset"
                ),
            },
            ApplicabilityCheck {
                name: "explicit_finite_bounds".to_owned(),
                passed: true,
                detail: format!("bounded_variable_count={bounded_var_count}"),
            },
        ],
        certificates: certs,
        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
        ir: Some(ctx.ir),
        inputs_doc: WireJson::obj([
            ("law_module", WireJson::Str(req.law_module.clone())),
            ("snapshot", WireJson::Str(snap.id.clone())),
            ("subject", WireJson::Str(primary_subject.id.clone())),
            ("module", WireJson::Str(module_name)),
            ("out_dir", WireJson::Str(req.out_dir.display().to_string())),
        ]),
    })
}

fn validate_handle_override_value(val: &IrValue) -> IrResult<()> {
    match val {
        IrValue::Bool(_) | IrValue::Int(_) | IrValue::None => Ok(()),
        IrValue::Ctor { args, .. } if args.is_empty() => Ok(()),
        IrValue::Some(inner) => match inner.as_ref() {
            IrValue::Bool(_) | IrValue::Int(_) => Ok(()),
            IrValue::Ctor { args, .. } if args.is_empty() => Ok(()),
            _ => Err(IrError::unsupported(
                "unsupported_handle_value",
                "nested or non-scalar Option candidate value is unsupported in TLA+ export",
            )),
        },
        _ => Err(IrError::unsupported(
            "unsupported_handle_value",
            "non-nullary constructor or unsupported candidate value in TLA+ export",
        )),
    }
}

fn collect_checked_explicit_subjects(req: &TlaExportRequest) -> IrResult<Vec<String>> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for s in &req.subjects {
        if !seen.insert(s.clone()) {
            return Err(IrError::usage(
                "duplicate_subject",
                format!("duplicate `--subject {s}` specified"),
            ));
        }
        out.push(s.clone());
    }
    if let Some(s) = &req.subject
        && seen.insert(s.clone())
    {
        out.push(s.clone());
    }
    Ok(out)
}

fn filter_selected_ops<'a>(
    law_module: &str,
    all_ops: &[&'a IrOperation],
    filter: &[String],
) -> IrResult<(Vec<&'a IrOperation>, Vec<String>)> {
    if filter.is_empty() {
        return Ok((all_ops.to_vec(), Vec::new()));
    }
    let mut selected = Vec::new();
    let mut seen_qnames = BTreeSet::new();
    let mut selected_names = Vec::new();
    for raw in filter {
        let matched: Vec<&'a IrOperation> = if raw.contains('.') {
            all_ops
                .iter()
                .copied()
                .filter(|o| o.qname == *raw)
                .collect()
        } else {
            all_ops.iter().copied().filter(|o| o.name == *raw).collect()
        };
        match matched.as_slice() {
            [op] => {
                if !seen_qnames.insert(op.qname.clone()) {
                    return Err(IrError::usage(
                        "duplicate_op",
                        format!("duplicate `--op {raw}` specified"),
                    ));
                }
                selected.push(*op);
                selected_names.push(op.name.clone());
            }
            [] => {
                return Err(IrError::usage(
                    "unknown_op",
                    format!(
                        "operation `{raw}` not found in law module `{law_module}` (available: [{}])",
                        all_ops
                            .iter()
                            .map(|o| o.name.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                ));
            }
            _ => {
                return Err(IrError::usage(
                    "ambiguous_op",
                    format!("operation `{raw}` is ambiguous in law module `{law_module}`"),
                ));
            }
        }
    }
    Ok((selected, selected_names))
}

fn resolve_projection_views<'a>(
    ir: &'a UnifiedIr,
    law_module: &str,
    raw_names: &[String],
    flag_name: &str,
) -> IrResult<Vec<&'a IrView>> {
    let mut out = Vec::with_capacity(raw_names.len());
    let mut seen = BTreeSet::new();
    for raw in raw_names {
        let found = if raw.contains('.') {
            ir.visibility_cover
                .views
                .get(raw)
                .map(|v| vec![v])
                .unwrap_or_default()
        } else {
            let local_key = format!("{law_module}.{raw}");
            if let Some(v) = ir.visibility_cover.views.get(&local_key) {
                vec![v]
            } else {
                let suffix = format!(".{raw}");
                ir.visibility_cover
                    .views
                    .values()
                    .filter(|v| v.qname.ends_with(&suffix))
                    .collect()
            }
        };
        match found.as_slice() {
            [v] => {
                if !seen.insert(v.qname.clone()) {
                    return Err(IrError::usage(
                        "duplicate_projection_view",
                        format!("duplicate `{flag_name} {raw}` specified"),
                    ));
                }
                out.push(*v);
            }
            [] => {
                return Err(IrError::invalid(
                    "unknown_view",
                    format!("{flag_name} view `{raw}` not found in IR"),
                ));
            }
            many => {
                return Err(IrError::usage(
                    "ambiguous_view",
                    format!(
                        "{flag_name} view `{raw}` is ambiguous: matches [{}]; use qualified `Module.view`",
                        many.iter()
                            .map(|v| v.qname.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                ));
            }
        }
    }
    Ok(out)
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

fn resolve_target_entities(
    law_module: &str,
    ops: &[&IrOperation],
    req_invs: &[&IrInvariant],
    constraint_views: &[&IrView],
    eventually_views: &[&IrView],
) -> IrResult<BTreeSet<String>> {
    let mut entities = BTreeSet::new();
    for op in ops {
        let mut op_has_entity = false;
        for (_, pty) in &op.params {
            if let ResolvedType::Entity(ent) = pty {
                entities.insert(ent.clone());
                op_has_entity = true;
            }
        }
        if !op_has_entity {
            return Err(IrError::unsupported(
                "unsupported_operation",
                format!("operation `{}` has no entity parameter", op.qname),
            ));
        }
    }
    for inv in req_invs {
        if inv.entity_params.is_empty() || !inv.scalar_params.is_empty() {
            return Err(IrError::unsupported(
                "unsupported_invariant",
                format!(
                    "required invariant `{}` must take entity parameters only for TLA+ export",
                    inv.qname
                ),
            ));
        }
        for (_, pty) in &inv.entity_params {
            let ResolvedType::Entity(ent) = pty else {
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
    }
    for v in constraint_views.iter().chain(eventually_views.iter()) {
        for (_, pty) in &v.params {
            if let ResolvedType::Entity(ent) = pty {
                entities.insert(ent.clone());
            }
        }
    }
    if entities.is_empty() {
        return Err(IrError::unsupported(
            "missing_target_entity",
            format!("law module `{law_module}` has no target entities for TLA+ export"),
        ));
    }
    Ok(entities)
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

fn resolve_subjects<'a>(
    snap: &'a IrSnapshot,
    target_entities: &BTreeSet<String>,
    explicit: &[String],
) -> IrResult<Vec<&'a IrSubject>> {
    if !explicit.is_empty() {
        let mut selected = Vec::with_capacity(explicit.len());
        let mut covered_entities = BTreeSet::new();
        for sub_id in explicit {
            let s = snap.subjects.get(sub_id).ok_or_else(|| {
                IrError::invalid(
                    "unknown_subject",
                    format!("subject `{sub_id}` not found in snapshot `{}`", snap.id),
                )
            })?;
            if !target_entities.contains(&s.type_qname) {
                let expected: Vec<&str> = target_entities.iter().map(String::as_str).collect();
                return Err(IrError::invalid(
                    "subject_type_mismatch",
                    format!(
                        "subject `{sub_id}` has type `{}` (expected one of [{}])",
                        s.type_qname,
                        expected.join(", ")
                    ),
                ));
            }
            covered_entities.insert(s.type_qname.clone());
            selected.push(s.as_ref());
        }
        // 複数エンティティで一部のみ `--subject` 指定された場合、残りのエンティティが一意主体なら自動補完、0 件または複数なら fail-closed
        for ent in target_entities {
            if covered_entities.contains(ent) {
                continue;
            }
            let matching: Vec<_> = snap
                .subjects
                .values()
                .filter(|s| &s.type_qname == ent)
                .collect();
            if matching.len() == 1 {
                selected.push(matching[0].as_ref());
                covered_entities.insert(ent.clone());
            } else {
                return Err(IrError::invalid(
                    "ambiguous_subject",
                    format!(
                        "snapshot `{}` has {} subjects of `{ent}`; pass `--subject ID` explicitly",
                        snap.id,
                        matching.len()
                    ),
                ));
            }
        }
        return Ok(selected);
    }

    let mut selected = Vec::with_capacity(target_entities.len());
    for ent in target_entities {
        let matching: Vec<_> = snap
            .subjects
            .values()
            .filter(|s| &s.type_qname == ent)
            .collect();
        if matching.len() == 1 {
            selected.push(matching[0].as_ref());
        } else {
            return Err(IrError::invalid(
                "ambiguous_subject",
                format!(
                    "snapshot `{}` has {} subjects of `{ent}`; pass `--subject ID` explicitly",
                    snap.id,
                    matching.len()
                ),
            ));
        }
    }
    Ok(selected)
}
