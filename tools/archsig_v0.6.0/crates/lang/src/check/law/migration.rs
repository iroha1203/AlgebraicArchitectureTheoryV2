//! `*.law` `migration` 宣言静的検査（phase / bridge / step DAG）。

use super::{
    LawDeclKind, ModuleScope, check_bool_expr, check_nonneg_cost, check_param_field, make_expr_env,
    resolve_decl_ref, resolve_params,
};
use crate::ast::law::{MigrationClause, MigrationDecl};
use crate::check::dag::topo_sort_dag;
use crate::check::schema::{CheckedSchemaCatalog, span_err};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{CheckedMigration, CheckedMigrationClause};
use std::collections::{BTreeMap, HashMap, HashSet};

pub(crate) fn check_migration_decl(
    mig: &MigrationDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedMigration> {
    let params = resolve_params(&mig.params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);

    let mut bridge_ids = HashSet::new();
    let mut phases = HashSet::new();
    let mut step_ids = HashSet::new();
    let mut step_edges: HashMap<String, (Span, Vec<String>)> = HashMap::new();
    let mut phase_whens: HashMap<String, Option<crate::typed::TypedExpr>> = HashMap::new();

    for clause in &mig.clauses {
        match clause {
            MigrationClause::Bridge { id, span, .. } => {
                if !bridge_ids.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_bridge",
                        format!("duplicate bridge `{id}` in migration `{}`", mig.name),
                    ));
                }
            }
            MigrationClause::Phase {
                id,
                when_expr,
                span,
                ..
            } => {
                if !phases.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_phase",
                        format!("duplicate phase `{id}` in migration `{}`", mig.name),
                    ));
                }
                let typed_w = when_expr
                    .as_ref()
                    .map(|w| check_bool_expr(w, &mut env, "`migration` `phase` `when`", files))
                    .transpose()?;
                phase_whens.insert(id.clone(), typed_w);
            }
            MigrationClause::Step {
                id, span, after, ..
            } => {
                if !step_ids.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_step",
                        format!("duplicate step `{id}` in migration `{}`", mig.name),
                    ));
                }
                step_edges.insert(id.clone(), (*span, after.clone()));
            }
            _ => {}
        }
    }

    let mut checked_clauses = Vec::with_capacity(mig.clauses.len());
    for clause in &mig.clauses {
        match clause {
            MigrationClause::MaxConcurrentChanges { value, .. } => {
                checked_clauses.push(CheckedMigrationClause::MaxConcurrentChanges(*value));
            }
            MigrationClause::MaxTemporaryBridges { value, .. } => {
                checked_clauses.push(CheckedMigrationClause::MaxTemporaryBridges(*value));
            }
            MigrationClause::MaxSteps { value, .. } => {
                checked_clauses.push(CheckedMigrationClause::MaxSteps(*value));
            }
            MigrationClause::Bridge {
                id,
                left,
                right,
                span,
            } => {
                for ep in [left, right] {
                    if !phases.contains(ep) && !step_ids.contains(ep) {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_bridge_endpoint",
                            format!("unknown phase or step `{ep}` referenced by bridge `{id}`"),
                        ));
                    }
                }
                checked_clauses.push(CheckedMigrationClause::Bridge {
                    id: id.clone(),
                    left: left.clone(),
                    right: right.clone(),
                });
            }
            MigrationClause::Phase { id, resource, .. } => {
                checked_clauses.push(CheckedMigrationClause::Phase {
                    id: id.clone(),
                    resource: *resource,
                    when_expr: phase_whens.remove(id).unwrap_or(None),
                });
            }
            MigrationClause::Step {
                id,
                from_phase,
                to_phase,
                via,
                changes,
                cost,
                width,
                after,
                span,
            } => {
                for p in from_phase.iter().chain(to_phase.iter()) {
                    if !phases.contains(p) {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_phase",
                            format!("unknown phase `{p}` referenced by step `{id}`"),
                        ));
                    }
                }
                let via_qname = if let Some(dref) = via {
                    let (qname, kind) = resolve_decl_ref(dref, scope, dref.span, files)?;
                    if !matches!(kind, LawDeclKind::Operation | LawDeclKind::Change) {
                        return Err(span_err(
                            files,
                            dref.span,
                            "invalid_step_via",
                            format!(
                                "`via {}` must reference an `operation` or `change`",
                                dref.joined()
                            ),
                        ));
                    }
                    Some(qname)
                } else {
                    None
                };
                let mut typed_changes = Vec::with_capacity(changes.len());
                for fref in changes {
                    let (owner_type_qname, _) = check_param_field(
                        &fref.target,
                        &fref.field,
                        fref.span,
                        &env,
                        schemas,
                        files,
                    )?;
                    typed_changes.push((fref.target.clone(), owner_type_qname, fref.field.clone()));
                }
                let checked_cost = cost
                    .as_ref()
                    .map(|c| check_nonneg_cost(c, *span, files))
                    .transpose()?;
                for dep in after {
                    if !step_ids.contains(dep) {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_step",
                            format!("step `{id}` depends on unknown step `{dep}`"),
                        ));
                    }
                }
                checked_clauses.push(CheckedMigrationClause::Step {
                    id: id.clone(),
                    from_phase: from_phase.clone(),
                    to_phase: to_phase.clone(),
                    via: via_qname,
                    changes: typed_changes,
                    cost: checked_cost,
                    width: *width,
                    after: after.clone(),
                });
            }
        }
    }

    check_step_dag(&step_edges, files)?;
    Ok(CheckedMigration {
        qname: format!("{mod_name}.{}", mig.name),
        short_name: mig.name.clone(),
        params,
        clauses: checked_clauses,
    })
}

fn check_step_dag(
    edges: &HashMap<String, (Span, Vec<String>)>,
    files: &[SourceFile],
) -> LangResult<()> {
    let ordered: BTreeMap<&str, &(Span, Vec<String>)> =
        edges.iter().map(|(k, v)| (k.as_str(), v)).collect();
    topo_sort_dag(
        ordered.keys().copied(),
        |id| Ok(ordered[id].1.iter().map(String::as_str).collect()),
        |id| {
            span_err(
                files,
                ordered[id].0,
                "migration_step_cycle",
                format!("cyclic `after` dependency involving step `{id}`"),
            )
        },
    )?;
    Ok(())
}
