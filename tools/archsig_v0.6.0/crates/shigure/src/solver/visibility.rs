//! AAT 第20章後半（§20.9–20.11）許容変更下の局所可視性・共有照合忠実性・最小公開補完
//! （`shigure_visibility`）計算核統合入口。

use super::visibility_affine::solve_affine;
use super::visibility_table::solve_finite_table;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::visibility::VisibilityOutcomeDetail;
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::visibility::CheckedVisibilityTask;
use crate::solver::runner::TaskRunner;

/// `shigure_visibility` の計算核入口（AAT 第20章 §20.9–20.11）。
pub fn solve_visibility_task(task: &CheckedVisibilityTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let spec = task.spec();
    let runner = TaskRunner::with_empty_clauses("visibility", domain.clone(), task.provenance());
    runner.run(|r| {
        r.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1)?;

        if spec.nonlinear_out_of_scope {
            r.fail(
                "affine_or_finite_visibility_scope",
                MathClause::AatCh20Set20Dot18,
                "nonlinear_out_of_scope",
            );
            return Err(SilenceReason::NonLinearRationalOrIntegerExistence {
                point_domain: r.point_domain().clone(),
                detail: "visibility completion handles finite tables and affine families; nonlinear infinite domain is outside decidable scope"
                    .to_owned(),
            });
        }
        r.check_passed(
            "affine_or_finite_visibility_scope",
            MathClause::AatCh20Set20Dot18,
        );

        let (checks, clauses) = r.checks_clauses_mut();
        let (detail, established) = if let Some(ft) = &spec.finite_table {
            solve_finite_table(ft, clauses, checks)?
        } else if let Some(af) = &spec.affine {
            solve_affine(af, &domain, clauses, checks)?
        } else {
            unreachable!("CheckedVisibilityTask guarantees exactly one of finite_table or affine")
        };

        let origins = collect_visibility_origins(task, &detail);
        r.add_origins(origins);
        let verdict = if established && detail.completion_exists && detail.reevaluation.matched {
            Verdict::Established
        } else {
            Verdict::Refuted
        };
        Ok((verdict, SolverDetail::Visibility(Box::new(detail))))
    })
}

fn collect_visibility_origins(
    task: &CheckedVisibilityTask,
    detail: &VisibilityOutcomeDetail,
) -> Vec<crate::ir::provenance::SourceRef> {
    let mut origins = task.provenance().origins.clone();
    if detail.initial_locally_visible && detail.initial_shared_faithful {
        return origins;
    }
    let selected: std::collections::HashSet<&str> = if detail.completion_exists {
        detail
            .minimal_completions
            .iter()
            .flat_map(|subset| subset.iter().map(String::as_str))
            .collect()
    } else {
        std::collections::HashSet::new()
    };
    let push_if_used =
        |id: &str, origin: &Provenance, origins: &mut Vec<crate::ir::provenance::SourceRef>| {
            let used = !detail.completion_exists || selected.contains(id);
            if used {
                for src in &origin.origins {
                    if !origins.contains(src) {
                        origins.push(src.clone());
                    }
                }
            }
        };
    let spec = task.spec();
    if let Some(ft) = &spec.finite_table {
        for cand in &ft.candidates {
            push_if_used(&cand.id, &cand.origin, &mut origins);
        }
    }
    if let Some(af) = &spec.affine {
        for cand in &af.candidates {
            push_if_used(&cand.id, &cand.origin, &mut origins);
        }
    }
    origins
}
