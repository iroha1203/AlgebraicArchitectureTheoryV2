//! `*.law` `migration` 宣言静的検査（phase / bridge / step DAG）。

use crate::ast::law::{MigrationClause, MigrationDecl};
use crate::check::law::{
    LawDeclKind, ModuleScope, check_bool_expr, check_nonneg_cost, check_param_field, make_expr_env,
    resolve_decl_ref, resolve_params,
};
use crate::check::schema::{CheckedSchemaCatalog, span_err};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{CheckedMigration, CheckedMigrationClause};
use std::collections::{HashMap, HashSet};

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
                if let Some(c) = cost {
                    check_nonneg_cost(c, *span, files)?;
                }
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
                    cost: cost.clone(),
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
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Visited,
    }
    fn dfs(
        id: &str,
        edges: &HashMap<String, (Span, Vec<String>)>,
        marks: &mut HashMap<String, Mark>,
        files: &[SourceFile],
    ) -> LangResult<()> {
        match marks.get(id) {
            Some(Mark::Visited) => return Ok(()),
            Some(Mark::Visiting) => {
                return Err(span_err(
                    files,
                    edges[id].0,
                    "migration_step_cycle",
                    format!("cyclic `after` dependency involving step `{id}`"),
                ));
            }
            None => {}
        }
        marks.insert(id.to_owned(), Mark::Visiting);
        for dep in &edges[id].1 {
            dfs(dep, edges, marks, files)?;
        }
        marks.insert(id.to_owned(), Mark::Visited);
        Ok(())
    }
    let mut marks = HashMap::new();
    for id in edges.keys() {
        dfs(id, edges, &mut marks, files)?;
    }
    Ok(())
}
