//! AAT 第18章（部分提示・欠測と開領域の確定評価）の計算核入口
//! （`shigure_partial`）。

use crate::ir::change::PointDomain;
use crate::ir::partial::{
    CheckedOpenDomainTask, CheckedPartialTask, CheckedQuantifierHierarchyTask,
    PartialRepresentation,
};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::occurrence_partial::PartialOutcomeDetail;
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::CoeffDomain;
use crate::solver::partial_affine::analyze_affine_partial;
use crate::solver::partial_completions::analyze_finite_partial;
use crate::solver::partial_open::{analyze_open_domain, analyze_quantifier_hierarchy};
use crate::solver::runner::{TaskRunner, default_point_domain};

/// `shigure_partial`（第18章）の計算核入口。
pub fn solve_partial_task(task: &CheckedPartialTask) -> SolverOutcome {
    let provenance = with_ch18_clauses(task.provenance());
    let (coeff_domain, point_domain) = match task.representation() {
        PartialRepresentation::Affine(aff) => (
            aff.coeff_domain.clone(),
            default_point_domain(&aff.coeff_domain),
        ),
        _ => (CoeffDomain::Z, PointDomain::RationalPoints),
    };
    let runner = TaskRunner::from_provenance("partial", coeff_domain, point_domain, provenance);
    runner.run(|r| {
        r.require_observed(
            task.undeclared_unobserved_slots(),
            MathClause::AatCh18Def18Dot1,
        )?;

        let comp = match task.representation() {
            PartialRepresentation::FiniteTable(fin) => {
                analyze_finite_partial(fin, task.eval_laws(), r.checks_mut())?
            }
            PartialRepresentation::Affine(aff) => analyze_affine_partial(aff, r.checks_mut())?,
            PartialRepresentation::UnsupportedClass { description } => {
                r.check_failed(
                    "supported_completion_class",
                    MathClause::AatCh18Def18Dot4,
                    description.clone(),
                );
                return Err(SilenceReason::UnsupportedCompletionClass {
                    detail: description.clone(),
                });
            }
        };

        let quantifier_hierarchy = task
            .quantifier_spec()
            .map(|q| analyze_quantifier_hierarchy(q, r.checks_mut()))
            .transpose()?;

        let open_domain = task
            .open_domain()
            .map(|od| analyze_open_domain(od, r.checks_mut()))
            .transpose()?;

        let required_law_refuted = task.eval_laws().iter().any(|law| {
            if !law.is_required_law {
                return false;
            }
            comp.law_evaluations
                .iter()
                .find(|s| s.law_name == law.name)
                .is_some_and(|s| {
                    s.supervaluation == "false"
                        || s.conditional_conclusion_eval.as_deref()
                            == Some("refuted_on_antecedent_domain")
                })
        });

        let affine_equation_refuted =
            matches!(task.representation(), PartialRepresentation::Affine(_))
                && comp
                    .law_evaluations
                    .iter()
                    .any(|s| s.supervaluation == "false");

        let verdict = if !comp.consistent || required_law_refuted || affine_equation_refuted {
            Verdict::Refuted
        } else {
            Verdict::Established
        };

        let detail = PartialOutcomeDetail {
            completion_consistent: comp.consistent,
            completion_count: comp.completion_count,
            minimal_inconsistent_subsets: comp.minimal_inconsistent_subsets,
            mus_verified: comp.mus_verified,
            law_evaluations: comp.law_evaluations,
            kleene_soundness_verified: comp.kleene_soundness_verified,
            quantifier_hierarchy,
            open_domain,
        };

        Ok((verdict, SolverDetail::Partial(Box::new(detail))))
    })
}

/// 単独検証済み `OpenDomainSpec` を直接評価する（ダミー `PartialTaskSpec` 不要）。
pub fn solve_open_domain_task(task: &CheckedOpenDomainTask) -> SolverOutcome {
    let provenance = with_ch18_clauses(task.provenance());
    let runner = TaskRunner::from_provenance(
        "partial",
        CoeffDomain::Z,
        PointDomain::RationalPoints,
        provenance,
    );
    runner.run(|r| {
        let open_domain = Some(analyze_open_domain(task.spec(), r.checks_mut())?);
        let detail = PartialOutcomeDetail {
            completion_consistent: true,
            completion_count: None,
            minimal_inconsistent_subsets: Vec::new(),
            mus_verified: true,
            law_evaluations: Vec::new(),
            kleene_soundness_verified: true,
            quantifier_hierarchy: None,
            open_domain,
        };
        Ok((
            Verdict::Established,
            SolverDetail::Partial(Box::new(detail)),
        ))
    })
}

/// 単独検証済み `QuantifierHierarchySpec` を直接評価する（ダミー `PartialTaskSpec` 不要）。
pub fn solve_quantifier_hierarchy_task(task: &CheckedQuantifierHierarchyTask) -> SolverOutcome {
    let provenance = with_ch18_clauses(task.provenance());
    let runner = TaskRunner::from_provenance(
        "partial",
        CoeffDomain::Z,
        PointDomain::RationalPoints,
        provenance,
    );
    runner.run(|r| {
        let quantifier_hierarchy = Some(analyze_quantifier_hierarchy(task.spec(), r.checks_mut())?);
        let detail = PartialOutcomeDetail {
            completion_consistent: true,
            completion_count: None,
            minimal_inconsistent_subsets: Vec::new(),
            mus_verified: true,
            law_evaluations: Vec::new(),
            kleene_soundness_verified: true,
            quantifier_hierarchy,
            open_domain: None,
        };
        Ok((
            Verdict::Established,
            SolverDetail::Partial(Box::new(detail)),
        ))
    })
}

fn with_ch18_clauses(base: &Provenance) -> Provenance {
    let mut prov = base.clone();
    for clause in [
        MathClause::AatCh18Def18Dot1,
        MathClause::AatCh18Thm18Dot3,
        MathClause::AatCh18Def18Dot4,
        MathClause::AatCh18Thm18Dot6,
        MathClause::AatCh18Prop18Dot9,
        MathClause::AatCh18Prop18Dot11,
        MathClause::AatCh18Thm18Dot12,
        MathClause::AatCh18Prop18Dot14,
        MathClause::AatCh18Thm18Dot16,
        MathClause::AatCh18Thm18Dot18,
    ] {
        if !prov.clauses.contains(&clause) {
            prov.clauses.push(clause);
        }
    }
    prov
}
