//! `archsig tla export`: 検査済み ArchSig 3 入力から対応表付き TLA+ 仕様（`.tla` / `.cfg` / `tla-mapping.json`）を生成する。

use super::expr::{ExprContext, translate_expr};
use super::{
    TLA_EXPORT_FORMAT, TLA_MAPPING_FORMAT, invalid_issue, is_valid_tla_module_name,
    prepare_output_dir, sanitize_tla_var, unsupported_issue, write_output_file,
};
use crate::cli::{IntBound, TlaExportArgs, active_out_options, emit_progress};
use crate::commands::{CommandOutput, read_bounded};
use crate::run::{Signals, output};
use archsig_common::canonical::{Json, JsonObject, sha256_digest};
use archsig_common::control::Control;
use archsig_common::issue::Code;
use archsig_common::types::Type;
use archsig_input::archmap::{Slot, Value};
use archsig_input::input::{InputSources, InputStatus, check_inputs};
use archsig_input::law::ast::{ExprKind, Role};
use archsig_input::law::model::Signature;
use archsig_input::result::Status;
use std::collections::{BTreeMap, BTreeSet};

struct FieldSpec {
    short_name: String,
    full_name: String,
    tla_var: String,
    ty: ScalarKind,
    init_tla: String,
    bound: Option<IntBound>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarKind {
    Z,
    Bool,
}

impl ScalarKind {
    fn label(self) -> &'static str {
        match self {
            ScalarKind::Z => "Z",
            ScalarKind::Bool => "Bool",
        }
    }
}

struct ActionSpec {
    archsig_name: String,
    short_name: String,
    tla_action: String,
    tla_body: String,
}

struct LawSpec {
    archsig_name: String,
    short_name: String,
    tla_invariant: String,
    tla_body: String,
}

pub fn execute(
    args: &TlaExportArgs,
    max_file_bytes: u64,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<CommandOutput, crate::run::Outcome> {
    emit_progress("tla export: reading and checking ArchSig 3-input bundle");
    let mut def_bytes = Vec::with_capacity(args.atom_definitions.len());
    for path in &args.atom_definitions {
        def_bytes.push(read_bounded(path, max_file_bytes, signals)?);
    }
    let law_bytes = read_bounded(&args.law, max_file_bytes, signals)?;
    let map_bytes = read_bounded(&args.archmap, max_file_bytes, signals)?;

    let sources = InputSources::from_bytes(def_bytes, law_bytes, map_bytes);
    let checked = check_inputs(sources, control).map_err(|failure| {
        let (status, code) = match failure.status() {
            InputStatus::Invalid => (Status::Invalid, 65),
            InputStatus::Unsupported => (Status::Unsupported, 69),
            InputStatus::Interrupted => (Status::Interrupted, 75),
            InputStatus::Error => (Status::Error, 70),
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

    // 2. 対象 entity 型を change / required law の第 1 引数から一意に決定
    let mut entity_candidates: BTreeSet<String> = BTreeSet::new();
    for decl in &reading_decls {
        match &decl.signature {
            Signature::Change { params, .. } | Signature::Law { params, .. } => {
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
    let entity_full = entity_candidates.into_iter().next().unwrap();

    // 3. 対象 snapshot と subject を解決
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

    // 5. Entity フィールドの観測値・有限境界を厳格検査（未観測・境界欠落は fail-closed）
    let entity_prefix = format!("{entity_full}.");
    let mut fields: Vec<FieldSpec> = Vec::new();
    let mut field_to_var: BTreeMap<String, String> = BTreeMap::new();
    let mut used_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_bounded_int = false;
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
                let bound = args
                    .bounds
                    .get(&short_name)
                    .or_else(|| args.bounds.get(&full_name))
                    .copied()
                    .ok_or_else(|| {
                        invalid_issue(
                            signals,
                            Code::Syntax,
                            format!(
                                "missing explicit finite bound for Z field `{short_name}`: pass --bound {short_name}=MIN..MAX"
                            ),
                        )
                    })?;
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
                has_bounded_int = true;
                assumptions.push(format!(
                    "state_bound:{short_name} in {}..{}",
                    bound.min, bound.max
                ));
                (n_str, Some(bound))
            }
            (ScalarKind::Bool, Value::Bool(b)) => {
                (if *b { "TRUE" } else { "FALSE" }.to_owned(), None)
            }
            _ => {
                return Err(unsupported_issue(
                    signals,
                    format!("mismatched value representation on `{full_name}`"),
                ));
            }
        };
        let mut tla_var = sanitize_tla_var(&short_name);
        while !used_vars.insert(tla_var.clone()) {
            tla_var.push('_');
        }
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

    if fields.is_empty() {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!("entity `{entity_full}` has no state fields to export"),
        ));
    }

    // 5. `change` 宣言 → TLA+ アクション、`law required` → TLA+ 不変条件へ変換
    let mut actions: Vec<ActionSpec> = Vec::new();
    let mut laws: Vec<LawSpec> = Vec::new();
    let mut excluded_optional_laws: Vec<String> = Vec::new();
    let all_vars: Vec<String> = fields.iter().map(|f| f.tla_var.clone()).collect();

    for decl in &reading_decls {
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
                let mut extra_params = BTreeSet::new();
                let mut quant_binders = Vec::new();
                for p in params.iter().skip(1) {
                    extra_params.insert(p.name.clone());
                    match &p.ty {
                        Type::Bool => quant_binders.push(format!("{} \\in BOOLEAN", p.name)),
                        Type::Z => {
                            let key_full = format!("{short_name}.{}", p.name);
                            let bound = args
                                .param_bounds
                                .get(&key_full)
                                .or_else(|| args.param_bounds.get(&p.name))
                                .copied()
                                .ok_or_else(|| {
                                    invalid_issue(
                                        signals,
                                        Code::Syntax,
                                        format!(
                                            "missing explicit finite domain for Z parameter `{key_full}`: pass --param {key_full}=MIN..MAX"
                                        ),
                                    )
                                })?;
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
                            has_bounded_int = true;
                            assumptions.push(format!(
                                "param_domain:{key_full} in {}..{}",
                                bound.min, bound.max
                            ));
                            quant_binders
                                .push(format!("{} \\in {}..{}", p.name, bound.min, bound.max));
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
                    extra_params: &extra_params,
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
                actions.push(ActionSpec {
                    archsig_name: decl.name.clone(),
                    tla_action: format!("Action_{short_name}"),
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
                let empty_extra = BTreeSet::new();
                let ctx = ExprContext {
                    decl_name: &decl.name,
                    entity_param: &params[0].name,
                    field_to_var: &field_to_var,
                    extra_params: &empty_extra,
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
                laws.push(LawSpec {
                    archsig_name: decl.name.clone(),
                    tla_invariant: format!("Inv_{short_name}"),
                    short_name,
                    tla_body: inv_body,
                });
            }
            Signature::View { .. } | Signature::Local { .. } | Signature::Relation { .. } => {}
            _ => {}
        }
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

    let module_name = args
        .module
        .clone()
        .unwrap_or_else(|| format!("{}_{}", args.reading, snapshot.id));
    if !is_valid_tla_module_name(&module_name) {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!("invalid TLA+ module name `{module_name}`: must match [A-Za-z][A-Za-z0-9_]*"),
        ));
    }

    let correspondence_kind = if has_bounded_int {
        "finite_model_bounded"
    } else {
        "exact_finite_domain"
    };
    assumptions.push("interleaving_semantics:single_action_per_step".to_owned());
    assumptions.push(format!("check_deadlock:{}", args.check_deadlock));

    // 6. `.tla` と `.cfg` テキスト生成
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

    // 7. 出力ディレクトリへ `.tla`, `.cfg`, `tla-mapping.json` を書込
    let out_opts = active_out_options();
    prepare_output_dir(&args.out, out_opts, signals)?;
    let tla_path = args.out.join(format!("{module_name}.tla"));
    let cfg_path = args.out.join(format!("{module_name}.cfg"));
    let mapping_path = args.out.join("tla-mapping.json");

    let tla_digest = sha256_digest(tla_text.as_bytes());
    let cfg_digest = sha256_digest(cfg_text.as_bytes());

    let mapping_json = build_mapping_json(
        &module_name,
        &args.reading,
        &snapshot.id,
        &subject.id,
        &entity_full,
        correspondence_kind,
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
    let mapping_bytes = format!(
        "{}\n",
        crate::cli::format::render_json_value(&mapping_json, crate::cli::OutputFormat::Pretty)
    );

    write_output_file(&tla_path, tla_text.as_bytes(), out_opts, signals)?;
    write_output_file(&cfg_path, cfg_text.as_bytes(), out_opts, signals)?;
    write_output_file(&mapping_path, mapping_bytes.as_bytes(), out_opts, signals)?;

    let summary = Json::obj([
        ("format", Json::str(TLA_EXPORT_FORMAT)),
        ("semantics", Json::str(archsig_input::law::SEMANTICS)),
        ("module", Json::str(&module_name)),
        ("reading", Json::str(&args.reading)),
        ("snapshot", Json::str(&snapshot.id)),
        ("subject", Json::str(&subject.id)),
        ("entity", Json::str(&entity_full)),
        ("correspondence_kind", Json::str(correspondence_kind)),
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

#[allow(clippy::too_many_arguments)]
fn render_tla_module(
    module: &str,
    reading: &str,
    snapshot: &str,
    subject: &str,
    entity: &str,
    correspondence_kind: &str,
    fields: &[FieldSpec],
    actions: &[ActionSpec],
    laws: &[LawSpec],
) -> String {
    let mut out = String::new();
    out.push_str(&format!("---- MODULE {module} ----\n"));
    out.push_str("(* Generated by archsig tla export (language-independent). *)\n");
    out.push_str(&format!(
        "(* Source: reading={reading}, snapshot={snapshot}, subject={subject}, entity={entity} *)\n"
    ));
    out.push_str(&format!(
        "(* Correspondence: {correspondence_kind} (finite model check != unconditional universal proof) *)\n"
    ));
    out.push_str("EXTENDS Integers\n\n");

    let var_names: Vec<&str> = fields.iter().map(|f| f.tla_var.as_str()).collect();
    out.push_str(&format!("VARIABLES {}\n\n", var_names.join(", ")));
    out.push_str(&format!("vars == <<{}>>\n\n", var_names.join(", ")));

    out.push_str("TypeOK ==\n");
    for f in fields {
        let dom = match (f.ty, f.bound) {
            (ScalarKind::Z, Some(b)) => format!("{}..{}", b.min, b.max),
            (ScalarKind::Bool, _) => "BOOLEAN".to_owned(),
            (ScalarKind::Z, None) => "Int".to_owned(),
        };
        out.push_str(&format!("  /\\ {} \\in {dom}\n", f.tla_var));
    }
    out.push('\n');

    out.push_str("Init ==\n");
    for f in fields {
        out.push_str(&format!("  /\\ {} = {}\n", f.tla_var, f.init_tla));
    }
    out.push('\n');

    for act in actions {
        out.push_str(&format!(
            "(* ArchSig change: {} *)\n{} ==\n{}\n\n",
            act.archsig_name, act.tla_action, act.tla_body
        ));
    }

    out.push_str("Next ==\n");
    for act in actions {
        out.push_str(&format!("  \\/ {}\n", act.tla_action));
    }
    out.push('\n');

    out.push_str("Spec == Init /\\ [][Next]_vars\n\n");

    for inv in laws {
        out.push_str(&format!(
            "(* ArchSig required law: {} *)\n{} ==\n  {}\n\n",
            inv.archsig_name, inv.tla_invariant, inv.tla_body
        ));
    }

    out.push_str("====\n");
    out
}

fn render_tla_cfg(laws: &[LawSpec], check_deadlock: bool) -> String {
    let mut out = String::new();
    out.push_str("INIT Init\n");
    out.push_str("NEXT Next\n");
    out.push_str(&format!(
        "CHECK_DEADLOCK {}\n",
        if check_deadlock { "TRUE" } else { "FALSE" }
    ));
    out.push_str("INVARIANT TypeOK\n");
    for inv in laws {
        out.push_str(&format!("INVARIANT {}\n", inv.tla_invariant));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn build_mapping_json(
    module: &str,
    reading: &str,
    snapshot: &str,
    subject: &str,
    entity: &str,
    correspondence_kind: &str,
    law_model_digest: &str,
    archmap_model_digest: &str,
    tla_digest: &str,
    cfg_digest: &str,
    check_deadlock: bool,
    fields: &[FieldSpec],
    actions: &[ActionSpec],
    laws: &[LawSpec],
    excluded_optional_laws: &[String],
    assumptions: &[String],
) -> Json {
    let vars_json: Vec<Json> = fields
        .iter()
        .map(|f| {
            let mut obj = JsonObject::from([
                ("archsig_field".into(), Json::str(&f.full_name)),
                ("short_field".into(), Json::str(&f.short_name)),
                ("tla_var".into(), Json::str(&f.tla_var)),
                ("type".into(), Json::str(f.ty.label())),
                ("init_tla".into(), Json::str(&f.init_tla)),
            ]);
            if let Some(b) = f.bound {
                obj.insert(
                    "bound".into(),
                    Json::obj([
                        ("min", Json::str(b.min.to_string())),
                        ("max", Json::str(b.max.to_string())),
                    ]),
                );
            }
            Json::Obj(obj)
        })
        .collect();

    let actions_json: Vec<Json> = actions
        .iter()
        .map(|a| {
            Json::obj([
                ("archsig_change", Json::str(&a.archsig_name)),
                ("short_name", Json::str(&a.short_name)),
                ("tla_action", Json::str(&a.tla_action)),
            ])
        })
        .collect();

    let invs_json: Vec<Json> = laws
        .iter()
        .map(|l| {
            Json::obj([
                ("archsig_law", Json::str(&l.archsig_name)),
                ("short_name", Json::str(&l.short_name)),
                ("tla_invariant", Json::str(&l.tla_invariant)),
            ])
        })
        .collect();

    Json::obj([
        ("format", Json::str(TLA_MAPPING_FORMAT)),
        ("semantics", Json::str(archsig_input::law::SEMANTICS)),
        ("module", Json::str(module)),
        ("reading", Json::str(reading)),
        ("snapshot", Json::str(snapshot)),
        ("subject", Json::str(subject)),
        ("entity", Json::str(entity)),
        ("correspondence_kind", Json::str(correspondence_kind)),
        ("check_deadlock", Json::Bool(check_deadlock)),
        (
            "digests",
            Json::obj([
                ("law_model_digest", Json::str(law_model_digest)),
                ("archmap_model_digest", Json::str(archmap_model_digest)),
                ("tla_bytes_digest", Json::str(tla_digest)),
                ("cfg_bytes_digest", Json::str(cfg_digest)),
            ]),
        ),
        ("variables", Json::Arr(vars_json)),
        ("actions", Json::Arr(actions_json)),
        ("invariants", Json::Arr(invs_json)),
        (
            "excluded_optional_laws",
            Json::Arr(excluded_optional_laws.iter().map(Json::str).collect()),
        ),
        (
            "assumptions",
            Json::Arr(assumptions.iter().map(Json::str).collect()),
        ),
    ])
}
