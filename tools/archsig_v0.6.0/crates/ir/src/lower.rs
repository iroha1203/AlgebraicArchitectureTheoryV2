//! `CheckedBundle` → `UnifiedIr` 低下（Lowering）と正規 SHA-256 ダイジェスト算出（`computations.md §1`）。

use crate::dep_graph::{DepGraphInputs, build_cech_cover, build_dependency_graph};
use crate::error::IrResult;
use crate::json_wire::WireJson;
use crate::lower_laws::{
    expand_view_supports, lower_change_model, lower_correspondence_model, lower_exposes,
    lower_invariants, lower_operation_system, lower_views,
};
use crate::model::{
    CandidateFamily, ConstraintSystem, FieldState, IrAliasCandidate, IrCandidate, IrDeclKind,
    IrInterpretation, IrRat, IrSnapshot, IrSubject, IrValue, ObjectModel, UnifiedIr,
    VisibilityCover,
};
use crate::provenance::{ProvenanceRef, resolve_provenance};
use archsig_lang::ast::archmap::{BranchVal, ValueExpr, ValueExprKind};
use archsig_lang::ast::law::{ChangeClause, CorrClause, FixTarget, MigrationClause};
use archsig_lang::ast::lock::LockFile;
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::digest::compute_schema_digests;
use archsig_lang::fmt::expr::format_expr;
use archsig_lang::lock::digest_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// 検証済み DSL バンドルから不変の 8 コンポーネント `UnifiedIr` を構成する。
pub fn lower_bundle(bundle: &CheckedBundle, root_dir: Option<&Path>) -> IrResult<UnifiedIr> {
    let origins = build_provenances(bundle, root_dir)?;
    let object_model = build_object_model(bundle, &origins)?;
    let candidate_family = build_candidate_family(bundle, &origins)?;

    let mut decl_kind_lookup = BTreeMap::new();
    for (mn, lm) in &bundle.laws.modules {
        for (dn, dk) in &lm.decl_kinds {
            decl_kind_lookup.insert(format!("{mn}.{dn}"), IrDeclKind::from_lang(*dk));
        }
    }

    let mut views = lower_views(&bundle.laws, &bundle.schemas);
    expand_view_supports(&mut views, &bundle.laws, &bundle.schemas);

    let exposes = lower_exposes(&bundle.laws, &bundle.schemas, &views);
    let invariants = lower_invariants(&bundle.laws, &bundle.schemas, &views);
    let cech_cover = build_cech_cover(&exposes, &invariants);
    let visibility_cover = VisibilityCover {
        views,
        exposes,
        cech_cover,
    };

    let constraint_system = ConstraintSystem { invariants };
    let operation_system = lower_operation_system(bundle, &origins, &visibility_cover.views)?;
    let change_model = lower_change_model(&bundle.laws, &bundle.schemas, &visibility_cover.views);
    let correspondence_model =
        lower_correspondence_model(&bundle.laws, &bundle.schemas, &visibility_cover.views);

    let dependency_graph = build_dependency_graph(&DepGraphInputs {
        object_model: &object_model,
        operation_system: &operation_system,
        visibility_cover: &visibility_cover,
        constraint_system: &constraint_system,
        change_model: &change_model,
        correspondence_model: &correspondence_model,
        candidate_family: &candidate_family,
        decl_kind_lookup: &decl_kind_lookup,
    });

    let schema_digests = compute_schema_digests(&bundle.schemas);
    let mut ir = UnifiedIr {
        workspace_name: bundle.workspace.name.clone(),
        limits: bundle.workspace.limits.clone(),
        object_model,
        operation_system,
        visibility_cover,
        constraint_system,
        change_model,
        correspondence_model,
        candidate_family,
        dependency_graph,
        ir_digest: String::new(),
    };
    ir.ir_digest = compute_ir_digest(&ir, &schema_digests);
    Ok(ir)
}

fn build_provenances(
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
) -> IrResult<BTreeMap<String, ProvenanceRef>> {
    let lock: Option<&LockFile> = bundle.lock.as_ref();
    let mut out = BTreeMap::new();
    for (oid, origin) in &bundle.archmap.origins {
        out.insert(oid.clone(), resolve_provenance(origin, lock, root_dir)?);
    }
    Ok(out)
}

fn build_object_model(
    bundle: &CheckedBundle,
    origins: &BTreeMap<String, ProvenanceRef>,
) -> IrResult<ObjectModel> {
    let mut aligns = Vec::new();
    for s in bundle.schemas.schemas.values() {
        aligns.extend(s.aligns.clone());
    }
    let mut snapshots = BTreeMap::new();
    for (sid, msnap) in &bundle.archmap.snapshots {
        let mut children_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (subj_id, msubj) in &msnap.subjects {
            if let Some(owner) = &msubj.owned_by {
                children_map
                    .entry(owner.clone())
                    .or_default()
                    .insert(subj_id.clone());
            }
        }
        let mut subjects = BTreeMap::new();
        for (subj_id, msubj) in &msnap.subjects {
            let mut fields = BTreeMap::new();
            let schema_fields: Vec<(String, ResolvedType)> = if msubj.is_arrow {
                bundle.schemas.arrows[&msubj.type_qname]
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect()
            } else {
                bundle.schemas.entities[&msubj.type_qname]
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect()
            };
            for (fname, fty) in schema_fields {
                if let Some(mf) = msubj.fields.get(&fname) {
                    fields.insert(
                        fname,
                        FieldState::Known {
                            value: lower_value_expr(&mf.value),
                            ty: mf.ty.clone(),
                            provenance: origins[&mf.origin_id].clone(),
                        },
                    );
                } else {
                    fields.insert(fname, FieldState::Missing { ty: fty });
                }
            }
            let arrow_endpoints = if msubj.is_arrow {
                let from_val = msubj
                    .fields
                    .get("from")
                    .and_then(|mf| extract_subject_ref(&mf.value))
                    .unwrap_or_default();
                let to_val = msubj
                    .fields
                    .get("to")
                    .and_then(|mf| extract_subject_ref(&mf.value))
                    .unwrap_or_default();
                Some((from_val, to_val))
            } else {
                None
            };
            subjects.insert(
                subj_id.clone(),
                IrSubject {
                    id: msubj.id.clone(),
                    type_qname: msubj.type_qname.clone(),
                    is_arrow: msubj.is_arrow,
                    owned_by: msubj.owned_by.clone(),
                    children: children_map.get(subj_id).cloned().unwrap_or_default(),
                    arrow_endpoints,
                    provenance: origins[&msubj.origin_id].clone(),
                    fields,
                    missing_map_keys: msubj.missing_map_keys.clone(),
                },
            );
        }
        snapshots.insert(
            sid.clone(),
            IrSnapshot {
                id: msnap.id.clone(),
                mode: msnap.mode,
                extends: msnap.extends.clone(),
                provenance: origins[&msnap.by_origin].clone(),
                using_schemas: msnap.using_schemas.clone(),
                subjects,
            },
        );
    }

    Ok(ObjectModel {
        schema_topo: bundle.schemas.topo_order.clone(),
        entities: bundle.schemas.entities.clone(),
        arrows: bundle.schemas.arrows.clone(),
        data_types: bundle.schemas.data_types.clone(),
        aligns,
        origins: origins.clone(),
        snapshot_topo: bundle.archmap.snapshot_topo.clone(),
        default_snapshot: bundle.archmap.default_snapshot.clone(),
        snapshots,
    })
}

fn extract_subject_ref(v: &ValueExpr) -> Option<String> {
    match &v.kind {
        ValueExprKind::SnapRef { subject, .. } | ValueExprKind::Ident(subject) => {
            Some(subject.clone())
        }
        ValueExprKind::Annotated { expr, .. } => extract_subject_ref(expr),
        _ => None,
    }
}

fn build_candidate_family(
    bundle: &CheckedBundle,
    origins: &BTreeMap<String, ProvenanceRef>,
) -> IrResult<CandidateFamily> {
    let mut candidates_by_snapshot = BTreeMap::new();
    let mut aliases_by_snapshot = BTreeMap::new();
    for (sid, msnap) in &bundle.archmap.snapshots {
        let mut cands = Vec::with_capacity(msnap.candidates.len());
        for mc in &msnap.candidates {
            cands.push(IrCandidate {
                snapshot: sid.clone(),
                subject: mc.subject.clone(),
                field: mc.field.clone(),
                value: lower_value_expr(&mc.value),
                provenance: origins[&mc.origin_id].clone(),
                from_snapshot: mc.from_snapshot.clone(),
                raw: mc.clone(),
            });
        }
        candidates_by_snapshot.insert(sid.clone(), cands);

        let mut aliases = Vec::with_capacity(msnap.aliases.len());
        for ma in &msnap.aliases {
            aliases.push(IrAliasCandidate {
                snapshot: sid.clone(),
                lhs: ma.lhs.clone(),
                rhs: ma.rhs.clone(),
                provenance: origins[&ma.origin_id].clone(),
                from_snapshot: ma.from_snapshot.clone(),
                raw: ma.clone(),
            });
        }
        aliases_by_snapshot.insert(sid.clone(), aliases);
    }

    let mut interpretations = BTreeMap::new();
    for (iid, interp) in &bundle.archmap.interpretations {
        let branch_origins = interp
            .branches
            .iter()
            .map(|b| (b.id.clone(), origins[&b.by_origin].clone()))
            .collect();
        interpretations.insert(
            iid.clone(),
            IrInterpretation {
                id: interp.id.clone(),
                on_snapshot: interp.on_snapshot.clone(),
                using_schemas: interp.using_schemas.clone(),
                branches: interp.branches.clone(),
                branch_origins,
            },
        );
    }

    Ok(CandidateFamily {
        candidates_by_snapshot,
        aliases_by_snapshot,
        interpretations,
    })
}

/// `ValueExpr` を決定論的かつ `Missing` と分離された `IrValue` へ変換する。
pub fn lower_value_expr(val: &ValueExpr) -> IrValue {
    match &val.kind {
        ValueExprKind::Missing | ValueExprKind::Unit => IrValue::Unit,
        ValueExprKind::Bool(b) => IrValue::Bool(*b),
        ValueExprKind::String(s) => IrValue::Str(s.clone()),
        ValueExprKind::Int(n) => IrValue::Int(n.clone()),
        ValueExprKind::Rat { num, den } => IrValue::Rat(IrRat::new(num.clone(), den.clone())),
        ValueExprKind::Fp(fp) => IrValue::Fp {
            value: fp.value.clone(),
            modulus: fp.modulus.clone(),
        },
        ValueExprKind::SnapRef { snapshot, subject } => IrValue::SubjectRef {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
        },
        ValueExprKind::Ident(s) => IrValue::Ident(s.clone()),
        ValueExprKind::None => IrValue::None,
        ValueExprKind::Some(inner) => IrValue::Some(Box::new(lower_value_expr(inner))),
        ValueExprKind::Annotated { expr, .. } => lower_value_expr(expr),
        ValueExprKind::Tuple(items) => IrValue::Tuple(items.iter().map(lower_value_expr).collect()),
        ValueExprKind::List(items) => IrValue::List(items.iter().map(lower_value_expr).collect()),
        ValueExprKind::Set(items) => {
            let mut vals: Vec<IrValue> = items.iter().map(lower_value_expr).collect();
            vals.sort();
            vals.dedup();
            IrValue::Set(vals)
        }
        ValueExprKind::Map(entries) => {
            let mut pairs: Vec<(IrValue, IrValue)> = entries
                .iter()
                .map(|(k, v)| (lower_value_expr(k), lower_value_expr(v)))
                .collect();
            pairs.sort();
            IrValue::Map(pairs)
        }
        ValueExprKind::Ctor { path, args } => IrValue::Ctor {
            path: path.joined(),
            args: args.iter().map(lower_value_expr).collect(),
        },
        ValueExprKind::Fn { params, body } => IrValue::Fn {
            params: params.iter().map(|p| p.name.clone()).collect(),
            body_repr: format_expr(body),
        },
    }
}

fn compute_ir_digest(ir: &UnifiedIr, schema_digests: &BTreeMap<String, String>) -> String {
    let schema_items: Vec<WireJson> = schema_digests
        .iter()
        .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
        .collect();
    let snap_summaries = digest_snapshots(ir);
    let cand_items = digest_candidates(ir);
    let op_items: Vec<WireJson> = ir
        .operation_system
        .operations
        .iter()
        .map(|(q, op)| {
            let mut assigns: Vec<String> = op
                .raw_ast
                .post_assigns
                .iter()
                .map(|pa| format!("{}.{}:={}", pa.target, pa.field, format_expr(&pa.value)))
                .collect();
            assigns.sort();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                ("class", WireJson::Str(op.class.as_str().to_owned())),
                (
                    "when",
                    op.raw_ast
                        .when_expr
                        .as_ref()
                        .map_or(WireJson::Null, |w| WireJson::Str(format_expr(w))),
                ),
                (
                    "assigns",
                    WireJson::Arr(assigns.into_iter().map(WireJson::Str).collect()),
                ),
            ])
        })
        .collect();
    let trace_items: Vec<WireJson> = ir
        .operation_system
        .traces
        .iter()
        .map(|(tid, tr)| {
            let entries: Vec<WireJson> = tr
                .entries
                .iter()
                .map(|e| {
                    let steps: Vec<String> = e
                        .steps
                        .iter()
                        .map(|s| {
                            let args: Vec<String> = s
                                .args
                                .iter()
                                .map(|a| format!("{:?}", lower_value_expr(a)))
                                .collect();
                            format!("{}({})", s.op, args.join(","))
                        })
                        .collect();
                    WireJson::Str(format!(
                        "[{}]=> {:?}",
                        steps.join(","),
                        lower_value_expr(&e.output)
                    ))
                })
                .collect();
            WireJson::obj([
                ("id", WireJson::Str(tid.clone())),
                ("origin", WireJson::Str(tr.provenance.origin_id.clone())),
                ("entries", WireJson::Arr(entries)),
            ])
        })
        .collect();
    let wire = WireJson::obj([
        ("workspace", WireJson::Str(ir.workspace_name.clone())),
        ("limits", WireJson::Str(ir.limits.to_json().canonical())),
        ("schemas", WireJson::Arr(schema_items)),
        ("snapshots", WireJson::Arr(snap_summaries)),
        ("candidates", cand_items),
        ("views", digest_views(ir)),
        ("exposes", digest_exposes(ir)),
        ("invariants", digest_invariants(ir)),
        ("operations", WireJson::Arr(op_items)),
        ("traces", WireJson::Arr(trace_items)),
        ("changes", digest_changes(ir)),
        ("corrs_and_migs", digest_corr_and_mig(ir)),
    ]);
    digest_bytes(wire.to_canonical_json_line().as_bytes())
}

fn digest_snapshots(ir: &UnifiedIr) -> Vec<WireJson> {
    ir.object_model
        .snapshots
        .iter()
        .map(|(sid, s)| {
            let subj_items: Vec<WireJson> = s
                .subjects
                .iter()
                .map(|(id, subj)| {
                    let field_items: Vec<WireJson> = subj
                        .fields
                        .iter()
                        .map(|(fnm, fs)| {
                            let tag = match fs {
                                FieldState::Known {
                                    value, provenance, ..
                                } => format!("known:{value:?}:{}", provenance.origin_id),
                                FieldState::Missing { ty } => format!("missing:{ty:?}"),
                            };
                            WireJson::obj([
                                ("field", WireJson::Str(fnm.clone())),
                                ("state", WireJson::Str(tag)),
                            ])
                        })
                        .collect();
                    WireJson::obj([
                        ("id", WireJson::Str(id.clone())),
                        ("type", WireJson::Str(subj.type_qname.clone())),
                        (
                            "owned_by",
                            subj.owned_by
                                .as_ref()
                                .map_or(WireJson::Null, |o| WireJson::Str(o.clone())),
                        ),
                        ("origin", WireJson::Str(subj.provenance.origin_id.clone())),
                        ("fields", WireJson::Arr(field_items)),
                        (
                            "missing_keys",
                            WireJson::Str(format!("{:?}", subj.missing_map_keys)),
                        ),
                    ])
                })
                .collect();
            WireJson::obj([
                ("id", WireJson::Str(sid.clone())),
                ("mode", WireJson::Str(s.mode.as_str().to_owned())),
                (
                    "extends",
                    s.extends
                        .as_ref()
                        .map_or(WireJson::Null, |e| WireJson::Str(e.clone())),
                ),
                ("subjects", WireJson::Arr(subj_items)),
            ])
        })
        .collect()
}

fn digest_candidates(ir: &UnifiedIr) -> WireJson {
    let cands: Vec<WireJson> = ir
        .candidate_family
        .candidates_by_snapshot
        .iter()
        .flat_map(|(sid, list)| {
            list.iter().map(move |c| {
                WireJson::Str(format!(
                    "{sid}:{}.{}={:?}@{}",
                    c.subject, c.field, c.value, c.provenance.origin_id
                ))
            })
        })
        .collect();
    let aliases: Vec<WireJson> = ir
        .candidate_family
        .aliases_by_snapshot
        .iter()
        .flat_map(|(sid, list)| {
            list.iter().map(move |a| {
                WireJson::Str(format!(
                    "{sid}:{}=={}@{}",
                    a.lhs, a.rhs, a.provenance.origin_id
                ))
            })
        })
        .collect();
    let interps: Vec<WireJson> = ir
        .candidate_family
        .interpretations
        .iter()
        .map(|(iid, it)| {
            let branches: Vec<WireJson> = it
                .branches
                .iter()
                .map(|b| {
                    let assigns: Vec<String> = b
                        .assigns
                        .iter()
                        .map(|(s, f, val, _)| match val {
                            BranchVal::Value(v) => format!("{s}.{f}={:?}", lower_value_expr(v)),
                            BranchVal::Expr(e) => format!("{s}.{f}={}", format_expr(e)),
                        })
                        .collect();
                    WireJson::obj([
                        ("id", WireJson::Str(b.id.clone())),
                        ("origin", WireJson::Str(b.by_origin.clone())),
                        (
                            "where",
                            b.where_expr
                                .as_ref()
                                .map_or(WireJson::Null, |w| WireJson::Str(format_expr(w))),
                        ),
                        (
                            "assigns",
                            WireJson::Arr(assigns.into_iter().map(WireJson::Str).collect()),
                        ),
                    ])
                })
                .collect();
            WireJson::obj([
                ("id", WireJson::Str(iid.clone())),
                ("on_snapshot", WireJson::Str(it.on_snapshot.clone())),
                ("branches", WireJson::Arr(branches)),
            ])
        })
        .collect();
    WireJson::obj([
        ("field_cands", WireJson::Arr(cands)),
        ("aliases", WireJson::Arr(aliases)),
        ("interpretations", WireJson::Arr(interps)),
    ])
}

fn digest_views(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.visibility_cover
            .views
            .iter()
            .map(|(q, v)| {
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    (
                        "cost",
                        v.observe_cost
                            .as_ref()
                            .map_or(WireJson::Null, |c| WireJson::Str(c.to_display_string())),
                    ),
                    ("body", WireJson::Str(format_expr(&v.raw_ast.body))),
                ])
            })
            .collect(),
    )
}

fn digest_exposes(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.visibility_cover
            .exposes
            .iter()
            .map(|(q, ex)| {
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("reads", WireJson::Str(format!("{:?}", ex.reads_fields))),
                    (
                        "opt_reads",
                        WireJson::Str(format!("{:?}", ex.optional_reads)),
                    ),
                    (
                        "when",
                        ex.raw_ast
                            .when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_expr(w))),
                    ),
                ])
            })
            .collect(),
    )
}

fn digest_invariants(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.constraint_system
            .invariants
            .iter()
            .map(|(q, inv)| {
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("class", WireJson::Str(inv.expr_class.label())),
                    (
                        "when",
                        inv.raw_ast
                            .when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_expr(w))),
                    ),
                    ("body", WireJson::Str(format_expr(&inv.raw_ast.body))),
                ])
            })
            .collect(),
    )
}

fn digest_changes(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.change_model
            .changes
            .iter()
            .map(|(q, ch)| {
                let allows: Vec<WireJson> = ch
                    .allows
                    .iter()
                    .map(|a| {
                        WireJson::Str(format!(
                            "{}.{}.{}={}",
                            a.target_param,
                            a.type_field.0,
                            a.type_field.1,
                            a.cost
                                .as_ref()
                                .map_or_else(|| "default".to_owned(), IrRat::to_display_string)
                        ))
                    })
                    .collect();
                let fix_items: Vec<WireJson> = ch
                    .raw_ast
                    .clauses
                    .iter()
                    .filter_map(|cl| match cl {
                        ChangeClause::Fix { target, .. } => Some(WireJson::Str(match target {
                            FixTarget::Decl(d) => d.joined(),
                            FixTarget::Field { target, field } => format!("{target}.{field}"),
                        })),
                        _ => None,
                    })
                    .collect();
                let goals: Vec<WireJson> = ch
                    .goal_exprs
                    .iter()
                    .map(|g| WireJson::Str(format_expr(g)))
                    .collect();
                let invs: Vec<WireJson> = ch
                    .invertible_exprs
                    .iter()
                    .map(|i| WireJson::Str(format_expr(i)))
                    .collect();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("allows", WireJson::Arr(allows)),
                    ("fixes", WireJson::Arr(fix_items)),
                    ("goals", WireJson::Arr(goals)),
                    ("invertibles", WireJson::Arr(invs)),
                    ("rem", WireJson::Bool(ch.has_rem_observation)),
                ])
            })
            .collect(),
    )
}

fn digest_corr_and_mig(ir: &UnifiedIr) -> WireJson {
    let corrs: Vec<WireJson> = ir
        .correspondence_model
        .correspondences
        .iter()
        .map(|(q, c)| {
            let clauses: Vec<WireJson> = c
                .raw_ast
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        CorrClause::Map { left, right, .. } => {
                            format!("map:{}->{}", format_expr(left), format_expr(right))
                        }
                        CorrClause::Lift {
                            target,
                            field,
                            expr,
                            ..
                        } => format!("lift:{target}.{field}={}", format_expr(expr)),
                        CorrClause::Domain { expr, .. } => format!("dom:{}", format_expr(expr)),
                        CorrClause::Preserve { target, .. } => {
                            format!("preserve:{}", target.joined())
                        }
                        CorrClause::Translate {
                            from_op, to_ops, ..
                        } => format!("translate:{from_op}->[{}]", to_ops.join(",")),
                        CorrClause::CheckWord { name, steps, .. } => {
                            format!("cw:{name}:{}", steps.len())
                        }
                        CorrClause::LiftWord {
                            name,
                            steps,
                            max_length,
                            ..
                        } => format!("lw:{name}:{}:{max_length:?}", steps.len()),
                        CorrClause::Symmetry { name, rules, .. } => {
                            format!("sym:{name}:{}", rules.len())
                        }
                        CorrClause::Transition { name, .. } => format!("tr:{name}"),
                        CorrClause::AllowSymmetry { names, .. } => {
                            format!("asym:[{}]", names.join(","))
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                ("clauses", WireJson::Arr(clauses)),
            ])
        })
        .collect();
    let migs: Vec<WireJson> = ir
        .correspondence_model
        .migrations
        .iter()
        .map(|(q, m)| {
            let clauses: Vec<WireJson> = m
                .raw_ast
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        MigrationClause::MaxConcurrentChanges { value, .. } => {
                            format!("mcc:{value}")
                        }
                        MigrationClause::MaxTemporaryBridges { value, .. } => {
                            format!("mtb:{value}")
                        }
                        MigrationClause::MaxSteps { value, .. } => format!("ms:{value}"),
                        MigrationClause::Bridge {
                            id, left, right, ..
                        } => format!("bridge:{id}:{left}:{right}"),
                        MigrationClause::Phase {
                            id,
                            resource,
                            when_expr,
                            ..
                        } => format!(
                            "phase:{id}:{resource:?}:{}",
                            when_expr.as_ref().map_or_else(String::new, format_expr)
                        ),
                        MigrationClause::Step {
                            id,
                            from_phase,
                            to_phase,
                            via,
                            cost,
                            after,
                            ..
                        } => format!(
                            "step:{id}:{from_phase:?}:{to_phase:?}:{}:{:?}:{}",
                            via.as_ref().map_or_else(String::new, |d| d.joined()),
                            cost,
                            after.join(",")
                        ),
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                ("clauses", WireJson::Arr(clauses)),
            ])
        })
        .collect();
    WireJson::obj([
        ("corrs", WireJson::Arr(corrs)),
        ("migs", WireJson::Arr(migs)),
    ])
}
