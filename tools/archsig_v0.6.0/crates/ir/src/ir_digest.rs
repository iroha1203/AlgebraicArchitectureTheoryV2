//! 8 コンポーネント `UnifiedIr` の正規 SHA-256 ダイジェスト算出（`Span` 非依存・`Debug` 書式非依存）。

use crate::json_wire::{WireJson, WireJsonExt};
use crate::lower::try_lower_value_expr_with_type;
use crate::model::{FieldState, IrValue, UnifiedIr};
use crate::typed::{
    InvariantRole, IrChangeClause, IrCorrClause, IrExposeClause, IrMigrationClause,
    escape_canonical_str, format_resolved_type, format_typed_expr,
};
use archsig_lang::check::archmap::{CheckedBranchVal, DefaultSnapshotResolution};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::lock::digest_bytes;
use std::collections::{BTreeMap, BTreeSet};

/// `UnifiedIr` とスキーマダイジェストから正規 SHA-256 ダイジェストを算出する（`Span` 完全に除外）。
pub(crate) fn compute_ir_digest(
    ir: &UnifiedIr,
    schema_digests: &BTreeMap<String, String>,
) -> String {
    let schema_items: Vec<WireJson> = schema_digests
        .iter()
        .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
        .collect();
    let wire = WireJson::obj([
        ("workspace", WireJson::Str(ir.workspace_name.clone())),
        ("limits", WireJson::Str(ir.limits.to_json().canonical())),
        ("schemas", WireJson::Arr(schema_items)),
        ("origins", WireJson::Arr(digest_origins(ir))),
        (
            "default_snapshot",
            digest_default_snapshot(&ir.object_model.default_snapshot),
        ),
        ("snapshots", WireJson::Arr(digest_snapshots(ir))),
        ("candidates", digest_candidates(ir)),
        ("views", digest_views(ir)),
        ("exposes", digest_exposes(ir)),
        ("invariants", digest_invariants(ir)),
        ("operations", digest_operations(ir)),
        ("traces", digest_traces(ir)),
        ("changes", digest_changes(ir)),
        ("corrs_and_migs", digest_corr_and_mig(ir)),
    ]);
    digest_bytes(wire.to_canonical_json_line().as_bytes())
}

fn opt_str_tag(s: Option<&str>) -> String {
    match s {
        Some(v) => format!("some({})", escape_canonical_str(v)),
        None => "none".to_owned(),
    }
}

fn opt_u64_tag(v: Option<u64>) -> String {
    match v {
        Some(n) => format!("some({n})"),
        None => "none".to_owned(),
    }
}

fn opt_usize_tag(v: Option<usize>) -> String {
    match v {
        Some(n) => format!("some({n})"),
        None => "none".to_owned(),
    }
}

fn format_missing_map_keys(m: &BTreeMap<String, BTreeSet<String>>) -> String {
    m.iter()
        .map(|(k, vs)| {
            let items: Vec<String> = vs.iter().map(|v| escape_canonical_str(v)).collect();
            format!("{}:[{}]", escape_canonical_str(k), items.join(","))
        })
        .collect::<Vec<_>>()
        .join(";")
}

fn digest_default_snapshot(res: &DefaultSnapshotResolution) -> WireJson {
    match res {
        DefaultSnapshotResolution::Unique(id) => WireJson::Str(format!("unique:{id}")),
        DefaultSnapshotResolution::Ambiguous(ids) => {
            WireJson::Str(format!("ambiguous:{}", ids.join(",")))
        }
        DefaultSnapshotResolution::None => WireJson::Str("none".to_owned()),
    }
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
                                    value,
                                    ty,
                                    provenance,
                                } => format!(
                                    "known:{}:{}:{}",
                                    format_ir_value(value),
                                    format_resolved_type(ty),
                                    provenance_digest_tag(provenance)
                                ),
                                FieldState::Missing { ty } => {
                                    format!("missing:{}", format_resolved_type(ty))
                                }
                            };
                            WireJson::obj([
                                ("field", WireJson::Str(fnm.clone())),
                                ("state", WireJson::Str(tag)),
                            ])
                        })
                        .collect();
                    let endpoints = match &subj.arrow_endpoints {
                        Some((f, t)) => WireJson::Str(format!(
                            "{}->{}",
                            opt_str_tag(f.as_deref()),
                            opt_str_tag(t.as_deref())
                        )),
                        None => WireJson::Null,
                    };
                    WireJson::obj([
                        ("id", WireJson::Str(id.clone())),
                        ("type", WireJson::Str(subj.type_qname.clone())),
                        ("is_arrow", WireJson::Bool(subj.is_arrow)),
                        (
                            "owned_by",
                            subj.owned_by
                                .as_ref()
                                .map_or(WireJson::Null, |o| WireJson::Str(o.clone())),
                        ),
                        ("arrow_endpoints", endpoints),
                        (
                            "origin",
                            WireJson::Str(provenance_digest_tag(&subj.provenance)),
                        ),
                        ("fields", WireJson::Arr(field_items)),
                        (
                            "missing_keys",
                            WireJson::Str(format_missing_map_keys(&subj.missing_map_keys)),
                        ),
                    ])
                })
                .collect();
            let comp_items: Vec<WireJson> = s
                .completes
                .iter()
                .map(|c| {
                    let filt = match &c.filter {
                        Some((f, sub)) => format!("where({f}=={sub})"),
                        None => "all".to_owned(),
                    };
                    WireJson::Str(format!(
                        "{}:{}:{}",
                        c.type_qname,
                        filt,
                        provenance_digest_tag(&c.provenance)
                    ))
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
                (
                    "origin",
                    WireJson::Str(provenance_digest_tag(&s.provenance)),
                ),
                (
                    "using_schemas",
                    WireJson::Arr(s.using_schemas.iter().cloned().map(WireJson::Str).collect()),
                ),
                ("subjects", WireJson::Arr(subj_items)),
                ("completes", WireJson::Arr(comp_items)),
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
                    "{sid}:{}.{}={}@{}<-{}",
                    c.subject,
                    c.field,
                    format_opt_ir_value(c.value.as_ref()),
                    provenance_digest_tag(&c.provenance),
                    c.from_snapshot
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
                    "{sid}:{}=={}@{}<-{}",
                    a.lhs,
                    a.rhs,
                    provenance_digest_tag(&a.provenance),
                    a.from_snapshot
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
                        .map(|(s, f, val, a_anc, _)| {
                            let val_s = match val {
                                CheckedBranchVal::Value(v) => {
                                    let subj_tq = b
                                        .params
                                        .iter()
                                        .find(|(pn, _)| pn == s)
                                        .and_then(|(_, ty)| match ty {
                                            ResolvedType::Entity(q)
                                            | ResolvedType::Ref(q)
                                            | ResolvedType::Owned { target: q, .. }
                                            | ResolvedType::Arrow(q) => Some(q.as_str()),
                                            _ => None,
                                        })
                                        .or_else(|| {
                                            ir.object_model
                                                .snapshots
                                                .get(&it.on_snapshot)
                                                .and_then(|snap| snap.subjects.get(s))
                                                .map(|subj| subj.type_qname.as_str())
                                        });
                                    let fty = subj_tq.and_then(|tq| {
                                        ir.object_model
                                            .entities
                                            .get(tq)
                                            .and_then(|e| {
                                                e.fields
                                                    .iter()
                                                    .find(|fi| &fi.name == f)
                                                    .map(|fi| fi.ty.clone())
                                            })
                                            .or_else(|| {
                                                ir.object_model.arrows.get(tq).and_then(|a| {
                                                    a.fields
                                                        .iter()
                                                        .find(|fi| &fi.name == f)
                                                        .map(|fi| fi.ty.clone())
                                                })
                                            })
                                    });
                                    let lowered = try_lower_value_expr_with_type(
                                        v,
                                        fty.as_ref(),
                                        &it.using_schemas,
                                        &ir.object_model.data_types,
                                    )
                                    .ok()
                                    .flatten();
                                    format!("{s}.{f}={}", format_opt_ir_value(lowered.as_ref()))
                                }
                                CheckedBranchVal::Expr(e) => {
                                    format!("{s}.{f}={}", format_typed_expr(e))
                                }
                            };
                            match a_anc {
                                Some(anc) => format!("{val_s}@{}", anc.raw),
                                None => val_s,
                            }
                        })
                        .collect();
                    let br_prov_tag = it
                        .branch_origins
                        .iter()
                        .find(|(bid, _)| bid == &b.id)
                        .map_or_else(|| b.by_origin.clone(), |(_, p)| provenance_digest_tag(p));
                    WireJson::obj([
                        ("id", WireJson::Str(b.id.clone())),
                        ("origin", WireJson::Str(br_prov_tag)),
                        ("params", WireJson::Str(format_resolved_params(&b.params))),
                        (
                            "where",
                            b.where_expr
                                .as_ref()
                                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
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
                (
                    "using_schemas",
                    WireJson::Arr(
                        it.using_schemas
                            .iter()
                            .cloned()
                            .map(WireJson::Str)
                            .collect(),
                    ),
                ),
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
                    ("params", WireJson::Str(format_resolved_params(&v.params))),
                    ("ret_ty", WireJson::Str(format_resolved_type(&v.ret_ty))),
                    (
                        "cost",
                        v.observe_cost
                            .as_ref()
                            .map_or(WireJson::Null, |c| WireJson::Str(c.to_display_string())),
                    ),
                    ("body", WireJson::Str(format_typed_expr(&v.body))),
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
                let clauses: Vec<WireJson> = ex
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            IrExposeClause::Reads(exprs) => {
                                let es: Vec<String> = exprs.iter().map(format_typed_expr).collect();
                                format!("reads:[{}]", es.join(","))
                            }
                            IrExposeClause::OptionalReads { expr, cost } => format!(
                                "opt_reads:{}@{}",
                                format_typed_expr(expr),
                                cost.as_ref().map_or_else(
                                    || "default".to_owned(),
                                    |c| c.to_display_string()
                                )
                            ),
                            IrExposeClause::ObserveCost { expr, cost } => format!(
                                "observe_cost:{}@{}",
                                format_typed_expr(expr),
                                cost.to_display_string()
                            ),
                        };
                        WireJson::Str(s)
                    })
                    .collect();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&ex.params))),
                    ("clauses", WireJson::Arr(clauses)),
                    (
                        "when",
                        ex.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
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
                let role_s = match inv.role {
                    InvariantRole::Required => "required",
                    InvariantRole::Optional => "optional",
                };
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("role", WireJson::Str(role_s.to_owned())),
                    (
                        "entity_params",
                        WireJson::Str(format_resolved_params(&inv.entity_params)),
                    ),
                    (
                        "scalar_params",
                        WireJson::Str(format_resolved_params(&inv.scalar_params)),
                    ),
                    ("class", WireJson::Str(inv.expr_class.label())),
                    (
                        "when",
                        inv.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    ("body", WireJson::Str(format_typed_expr(&inv.body))),
                ])
            })
            .collect(),
    )
}

fn digest_operations(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
            .operations
            .iter()
            .map(|(q, op)| {
                let mut assigns: Vec<String> = op
                    .post_assigns
                    .iter()
                    .map(|pa| {
                        format!(
                            "{}.{}@{}={}",
                            pa.target,
                            pa.field,
                            pa.owner_type_qname,
                            format_typed_expr(&pa.value)
                        )
                    })
                    .collect();
                assigns.sort();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&op.params))),
                    ("class", WireJson::Str(op.class.as_str().to_owned())),
                    (
                        "when",
                        op.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    (
                        "assigns",
                        WireJson::Arr(assigns.into_iter().map(WireJson::Str).collect()),
                    ),
                ])
            })
            .collect(),
    )
}

fn digest_traces(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
            .traces
            .iter()
            .map(|(tid, tr)| {
                let mut trace_schemas: Vec<String> = tr
                    .on_types
                    .iter()
                    .filter_map(|t| t.split('.').next().map(str::to_owned))
                    .collect();
                for s in &ir.object_model.schema_topo {
                    if !trace_schemas.contains(s) {
                        trace_schemas.push(s.clone());
                    }
                }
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
                                    .map(|a| {
                                        let lowered = try_lower_value_expr_with_type(
                                            a,
                                            None,
                                            &trace_schemas,
                                            &ir.object_model.data_types,
                                        )
                                        .ok()
                                        .flatten();
                                        format_opt_ir_value(lowered.as_ref())
                                    })
                                    .collect();
                                format!("{}({})", s.op, args.join(","))
                            })
                            .collect();
                        let lowered_out = try_lower_value_expr_with_type(
                            &e.output,
                            Some(&tr.observing),
                            &trace_schemas,
                            &ir.object_model.data_types,
                        )
                        .ok()
                        .flatten();
                        WireJson::Str(format!(
                            "[{}]=>{}",
                            steps.join(","),
                            format_opt_ir_value(lowered_out.as_ref())
                        ))
                    })
                    .collect();
                WireJson::obj([
                    ("id", WireJson::Str(tid.clone())),
                    (
                        "origin",
                        WireJson::Str(provenance_digest_tag(&tr.provenance)),
                    ),
                    (
                        "on_types",
                        WireJson::Arr(tr.on_types.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    (
                        "subject",
                        tr.subject
                            .as_ref()
                            .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
                    ),
                    (
                        "observing",
                        WireJson::Str(format_resolved_type(&tr.observing)),
                    ),
                    ("entries", WireJson::Arr(entries)),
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
                let clauses: Vec<WireJson> = ch
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            IrChangeClause::FixDecl(d) => format!("fix:decl:{d}"),
                            IrChangeClause::FixField {
                                target,
                                owner_type_qname,
                                field,
                            } => {
                                format!("fix:field:{target}.{field}@{owner_type_qname}")
                            }
                            IrChangeClause::Allow {
                                target,
                                owner_type_qname,
                                field,
                                value,
                                cost,
                            } => format!(
                                "allow:{target}.{field}@{owner_type_qname}={}@{}",
                                format_typed_expr(value),
                                cost.as_ref().map_or_else(
                                    || "default".to_owned(),
                                    |c| c.to_display_string()
                                )
                            ),
                            IrChangeClause::ObserveCost { expr, cost } => format!(
                                "observe_cost:{}@{}",
                                format_typed_expr(expr),
                                cost.to_display_string()
                            ),
                            IrChangeClause::Goal(expr) => {
                                format!("goal:{}", format_typed_expr(expr))
                            }
                            IrChangeClause::Invertible(expr) => {
                                format!("invertible:{}", format_typed_expr(expr))
                            }
                        };
                        WireJson::Str(s)
                    })
                    .collect();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&ch.params))),
                    (
                        "default_cost",
                        ch.default_cost
                            .as_ref()
                            .map_or(WireJson::Null, |c| WireJson::Str(c.to_display_string())),
                    ),
                    (
                        "when",
                        ch.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    ("clauses", WireJson::Arr(clauses)),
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
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        IrCorrClause::Map { left, right } => {
                            format!(
                                "map:{}->{}",
                                format_typed_expr(left),
                                format_typed_expr(right)
                            )
                        }
                        IrCorrClause::Lift {
                            target,
                            owner_type_qname,
                            field,
                            expr,
                        } => format!(
                            "lift:{target}.{field}@{owner_type_qname}={}",
                            format_typed_expr(expr)
                        ),
                        IrCorrClause::Domain(expr) => format!("dom:{}", format_typed_expr(expr)),
                        IrCorrClause::Preserve(target) => format!("preserve:{target}"),
                        IrCorrClause::Translate { from_op, to_ops } => {
                            format!("translate:{from_op}->[{}]", to_ops.join(","))
                        }
                        IrCorrClause::CheckWord {
                            name,
                            params,
                            steps,
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_typed_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "cw:{name}({}):[{}]",
                                format_resolved_params(params),
                                step_strs.join(";")
                            )
                        }
                        IrCorrClause::LiftWord {
                            name,
                            params,
                            steps,
                            max_length,
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_typed_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "lw:{name}({}):{}:[{}]",
                                format_resolved_params(params),
                                opt_u64_tag(*max_length),
                                step_strs.join(";")
                            )
                        }
                        IrCorrClause::Symmetry { name, rules } => {
                            let rule_strs: Vec<String> = rules
                                .iter()
                                .map(|r| format!("{}={}", r.lhs, r.rhs))
                                .collect();
                            format!("sym:{name}:[{}]", rule_strs.join(";"))
                        }
                        IrCorrClause::Transition { name } => format!("tr:{name}"),
                        IrCorrClause::AllowSymmetry { names } => {
                            format!("asym:[{}]", names.join(","))
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                (
                    "left_params",
                    WireJson::Str(format_resolved_params(&c.left_params)),
                ),
                (
                    "right_params",
                    WireJson::Str(format_resolved_params(&c.right_params)),
                ),
                (
                    "resolved_params",
                    WireJson::Str(format_resolved_params(&c.params)),
                ),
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
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        IrMigrationClause::MaxConcurrentChanges(value) => format!("mcc:{value}"),
                        IrMigrationClause::MaxTemporaryBridges(value) => format!("mtb:{value}"),
                        IrMigrationClause::MaxSteps(value) => format!("ms:{value}"),
                        IrMigrationClause::Bridge { id, left, right } => {
                            format!("bridge:{id}:{left}:{right}")
                        }
                        IrMigrationClause::Phase {
                            id,
                            resource,
                            when_expr,
                        } => format!(
                            "phase:{id}:{}:{}",
                            opt_u64_tag(*resource),
                            when_expr
                                .as_ref()
                                .map_or_else(String::new, format_typed_expr)
                        ),
                        IrMigrationClause::Step {
                            id,
                            from_phase,
                            to_phase,
                            via,
                            changes,
                            cost,
                            width,
                            after,
                        } => {
                            let ch_strs: Vec<String> = changes
                                .iter()
                                .map(|(t, oq, f)| format!("{t}.{f}@{oq}"))
                                .collect();
                            format!(
                                "step:{id}:{}:{}:{}:[{}]:{}:{}:{}",
                                opt_str_tag(from_phase.as_deref()),
                                opt_str_tag(to_phase.as_deref()),
                                via.as_deref().unwrap_or(""),
                                ch_strs.join(","),
                                cost.as_ref()
                                    .map_or_else(String::new, |c| c.to_display_string()),
                                opt_u64_tag(*width),
                                after.join(",")
                            )
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                ("params", WireJson::Str(format_resolved_params(&m.params))),
                ("clauses", WireJson::Arr(clauses)),
            ])
        })
        .collect();
    WireJson::obj([
        ("corrs", WireJson::Arr(corrs)),
        ("migs", WireJson::Arr(migs)),
    ])
}

fn format_resolved_params(params: &[(String, ResolvedType)]) -> String {
    params
        .iter()
        .map(|(n, t)| format!("{n}:{}", format_resolved_type(t)))
        .collect::<Vec<_>>()
        .join(",")
}

fn format_opt_ir_value(val: Option<&IrValue>) -> String {
    match val {
        Some(v) => format_ir_value(v),
        None => "missing".to_owned(),
    }
}

pub(crate) fn format_ir_value(val: &IrValue) -> String {
    match val {
        IrValue::Unit => "()".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Str(s) => escape_canonical_str(s),
        IrValue::Int(n) => n.to_string(),
        IrValue::Rat(r) => r.to_display_string(),
        IrValue::Fp { value, modulus } => format!("fp({value},{modulus})"),
        IrValue::SubjectRef { snapshot, subject } => format!("{snapshot}::{subject}"),
        IrValue::Ident(s) => format!("id({s})"),
        IrValue::None => "none".to_owned(),
        IrValue::Some(inner) => format!("some({})", format_ir_value(inner)),
        IrValue::Tuple(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value).collect();
            format!("({})", ss.join(","))
        }
        IrValue::List(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value).collect();
            format!("[{}]", ss.join(","))
        }
        IrValue::Set(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value).collect();
            format!("{{{}}}", ss.join(","))
        }
        IrValue::Map(pairs) => {
            let ss: Vec<String> = pairs
                .iter()
                .map(|(k, v)| format!("{}:{}", format_ir_value(k), format_ir_value(v)))
                .collect();
            format!("map{{{}}}", ss.join(","))
        }
        IrValue::Ctor { path, args } => {
            let ss: Vec<String> = args.iter().map(format_ir_value).collect();
            format!("{path}({})", ss.join(","))
        }
        IrValue::Fn { params, body_repr } => {
            format!("fn({})=>{body_repr}", params.join(","))
        }
    }
}

fn provenance_digest_tag(p: &crate::provenance::ProvenanceRef) -> String {
    let base = match (&p.anchor_path, &p.range_label) {
        (Some(ap), Some(rl)) => format!("{}@{ap}:{rl}", p.origin_id),
        (Some(ap), None) => format!("{}@{ap}", p.origin_id),
        _ => p.origin_id.clone(),
    };
    let span_s = match p.byte_span {
        Some((s, e)) => format!("some({s}..{e})"),
        None => "none".to_owned(),
    };
    format!(
        "{base}[{span_s}|{}..{}]",
        opt_usize_tag(p.line_start),
        opt_usize_tag(p.line_end)
    )
}

fn digest_origins(ir: &UnifiedIr) -> Vec<WireJson> {
    ir.object_model
        .origins
        .iter()
        .map(|(oid, pr)| {
            let byte_span_s = match pr.byte_span {
                Some((s, e)) => format!("some({s}..{e})"),
                None => "none".to_owned(),
            };
            WireJson::obj([
                ("id", WireJson::Str(oid.clone())),
                ("mode", WireJson::Str(pr.origin_mode.as_str().to_owned())),
                ("kind", WireJson::Str(pr.origin_kind.as_str().to_owned())),
                (
                    "anchor",
                    pr.anchor_path
                        .as_ref()
                        .map_or(WireJson::Null, |p| WireJson::Str(p.clone())),
                ),
                (
                    "range_label",
                    pr.range_label
                        .as_ref()
                        .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                ),
                ("byte_span", WireJson::Str(byte_span_s)),
                (
                    "lines",
                    WireJson::Str(format!(
                        "{}..{}",
                        opt_usize_tag(pr.line_start),
                        opt_usize_tag(pr.line_end)
                    )),
                ),
            ])
        })
        .collect()
}
