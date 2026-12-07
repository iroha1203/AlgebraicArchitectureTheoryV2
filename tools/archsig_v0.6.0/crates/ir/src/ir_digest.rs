//! 8 コンポーネント `UnifiedIr` の正規 SHA-256 ダイジェスト算出（`Span` 非依存・全意味要素網羅）。

use crate::json_wire::WireJson;
use crate::lower::lower_value_expr;
use crate::model::{FieldState, IrRat, IrValue, UnifiedIr};
use archsig_lang::ast::archmap::BranchVal;
use archsig_lang::ast::law::{ChangeClause, CorrClause, FixTarget, MigrationClause};
use archsig_lang::ast::types::{
    OwnerVar, Param, PrimitiveType, RatOrIntLit, TypeExpr, TypeExprKind,
};
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::fmt::expr::format_expr;
use archsig_lang::lock::digest_bytes;
use num_bigint::Sign;
use std::collections::BTreeMap;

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
                        Some((f, t)) => WireJson::Str(format!("{f:?}->{t:?}")),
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
                        ("origin", WireJson::Str(provenance_digest_tag(&subj.provenance))),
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
                ("origin", WireJson::Str(provenance_digest_tag(&s.provenance))),
                (
                    "using_schemas",
                    WireJson::Arr(s.using_schemas.iter().cloned().map(WireJson::Str).collect()),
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
                    "{sid}:{}.{}={}@{}<-{}",
                    c.subject,
                    c.field,
                    format_ir_value(&c.value),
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
                    a.lhs, a.rhs, provenance_digest_tag(&a.provenance), a.from_snapshot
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
                                BranchVal::Value(v) => {
                                    format!("{s}.{f}={}", format_ir_value(&lower_value_expr(v)))
                                }
                                BranchVal::Expr(e) => format!("{s}.{f}={}", format_expr(e)),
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
                let clauses: Vec<WireJson> = ex
                    .raw_ast
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            archsig_lang::ast::law::ExposeClause::Reads { exprs, .. } => {
                                let es: Vec<String> = exprs.iter().map(format_expr).collect();
                                format!("reads:[{}]", es.join(","))
                            }
                            archsig_lang::ast::law::ExposeClause::OptionalReads {
                                expr,
                                cost,
                                ..
                            } => format!(
                                "opt_reads:{}@{}",
                                format_expr(expr),
                                cost.as_ref()
                                    .map_or_else(|| "default".to_owned(), format_rat_or_int)
                            ),
                            archsig_lang::ast::law::ExposeClause::ObserveCost {
                                expr,
                                cost,
                                ..
                            } => format!(
                                "observe_cost:{}@{}",
                                format_expr(expr),
                                format_rat_or_int(cost)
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
                    ("role", WireJson::Str(format!("{:?}", inv.role))),
                    (
                        "params",
                        WireJson::Str(format_ast_params(&inv.raw_ast.params)),
                    ),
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

fn digest_operations(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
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
                    ("params", WireJson::Str(format_resolved_params(&op.params))),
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
            .collect(),
    )
}

fn digest_traces(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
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
                                    .map(|a| format_ir_value(&lower_value_expr(a)))
                                    .collect();
                                format!("{}({})", s.op, args.join(","))
                            })
                            .collect();
                        WireJson::Str(format!(
                            "[{}]=>{}",
                            steps.join(","),
                            format_ir_value(&lower_value_expr(&e.output))
                        ))
                    })
                    .collect();
                WireJson::obj([
                    ("id", WireJson::Str(tid.clone())),
                    ("origin", WireJson::Str(provenance_digest_tag(&tr.provenance))),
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
                    .raw_ast
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            ChangeClause::Fix { target, .. } => match target {
                                FixTarget::Decl(d) => format!("fix:decl:{}", d.joined()),
                                FixTarget::Field { target, field } => {
                                    format!("fix:field:{target}.{field}")
                                }
                            },
                            ChangeClause::Allow {
                                target,
                                field,
                                value,
                                cost,
                                ..
                            } => format!(
                                "allow:{target}.{field}={}@{}",
                                format_expr(value),
                                cost.as_ref()
                                    .map_or_else(|| "default".to_owned(), format_rat_or_int)
                            ),
                            ChangeClause::ObserveCost { expr, cost, .. } => format!(
                                "observe_cost:{}@{}",
                                format_expr(expr),
                                format_rat_or_int(cost)
                            ),
                            ChangeClause::Goal { expr, .. } => {
                                format!("goal:{}", format_expr(expr))
                            }
                            ChangeClause::Invertible { expr, .. } => {
                                format!("invertible:{}", format_expr(expr))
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
                        ch.raw_ast
                            .when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_expr(w))),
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
                        CorrClause::CheckWord {
                            name,
                            params,
                            steps,
                            ..
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "cw:{name}({}):[{}]",
                                format_ast_params(params),
                                step_strs.join(";")
                            )
                        }
                        CorrClause::LiftWord {
                            name,
                            params,
                            steps,
                            max_length,
                            ..
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "lw:{name}({}):{max_length:?}:[{}]",
                                format_ast_params(params),
                                step_strs.join(";")
                            )
                        }
                        CorrClause::Symmetry { name, rules, .. } => {
                            let rule_strs: Vec<String> = rules
                                .iter()
                                .map(|r| format!("{}={}", r.lhs, r.rhs))
                                .collect();
                            format!("sym:{name}:[{}]", rule_strs.join(";"))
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
                (
                    "left_params",
                    WireJson::Str(format_ast_params(&c.raw_ast.left_params)),
                ),
                (
                    "right_params",
                    WireJson::Str(format_ast_params(&c.raw_ast.right_params)),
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
                            changes,
                            cost,
                            width,
                            after,
                            ..
                        } => {
                            let ch_strs: Vec<String> = changes
                                .iter()
                                .map(|fr| format!("{}.{}", fr.target, fr.field))
                                .collect();
                            format!(
                                "step:{id}:{from_phase:?}:{to_phase:?}:{}:[{}]:{}:{width:?}:{}",
                                via.as_ref().map_or_else(String::new, |d| d.joined()),
                                ch_strs.join(","),
                                cost.as_ref().map_or_else(String::new, format_rat_or_int),
                                after.join(",")
                            )
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                (
                    "params",
                    WireJson::Str(format_ast_params(&m.raw_ast.params)),
                ),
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

fn format_ast_params(params: &[Param]) -> String {
    params
        .iter()
        .map(|p| format!("{}:{}", p.name, format_type_expr(&p.ty)))
        .collect::<Vec<_>>()
        .join(",")
}

fn format_type_expr(ty: &TypeExpr) -> String {
    match &ty.kind {
        TypeExprKind::Primitive(p) => match p {
            PrimitiveType::Unit => "Unit".to_owned(),
            PrimitiveType::Bool => "Bool".to_owned(),
            PrimitiveType::Text => "Text".to_owned(),
            PrimitiveType::Z => "Z".to_owned(),
            PrimitiveType::Q => "Q".to_owned(),
            PrimitiveType::Fp(m) => format!("Fp({m})"),
        },
        TypeExprKind::Ref(r) => format!("Ref({})", r.joined()),
        TypeExprKind::Owned { target, owner } => {
            let own = match owner {
                OwnerVar::SelfOwner => "self".to_owned(),
                OwnerVar::Ident(s) => s.clone(),
            };
            format!("Owned({},{own})", target.joined())
        }
        TypeExprKind::Tuple(ts) => {
            let ss: Vec<String> = ts.iter().map(format_type_expr).collect();
            format!("({})", ss.join(","))
        }
        TypeExprKind::List(t) => format!("List<{}>", format_type_expr(t)),
        TypeExprKind::Set(t) => format!("Set<{}>", format_type_expr(t)),
        TypeExprKind::Option(t) => format!("Option<{}>", format_type_expr(t)),
        TypeExprKind::Map(k, v) => format!("Map<{},{}>", format_type_expr(k), format_type_expr(v)),
        TypeExprKind::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("Fn({})->{}", ps.join(","), format_type_expr(ret))
        }
        TypeExprKind::Named(r) => r.joined(),
    }
}

fn format_resolved_type(ty: &ResolvedType) -> String {
    format!("{ty:?}")
}

fn format_rat_or_int(lit: &RatOrIntLit) -> String {
    match lit {
        RatOrIntLit::Int(n) => {
            if n.sign() == Sign::NoSign {
                "0".to_owned()
            } else {
                n.to_string()
            }
        }
        RatOrIntLit::Rat { num, den } => IrRat::new(num.clone(), den.clone()).to_display_string(),
    }
}

fn format_ir_value(val: &IrValue) -> String {
    match val {
        IrValue::Missing => "missing".to_owned(),
        IrValue::Unit => "()".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Str(s) => format!("{s:?}"),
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
    match (&p.anchor_path, &p.range_label) {
        (Some(ap), Some(rl)) => format!("{}@{ap}:{rl}", p.origin_id),
        (Some(ap), None) => format!("{}@{ap}", p.origin_id),
        _ => p.origin_id.clone(),
    }
}

fn digest_origins(ir: &UnifiedIr) -> Vec<WireJson> {
    ir.object_model
        .origins
        .iter()
        .map(|(oid, pr)| {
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
                ("byte_span", WireJson::Str(format!("{:?}", pr.byte_span))),
                (
                    "lines",
                    WireJson::Str(format!("{:?}..{:?}", pr.line_start, pr.line_end)),
                ),
            ])
        })
        .collect()
}
