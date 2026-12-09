//! 復元後の `ComparisonPair` へのパラメータ代入と表示文字列生成。

use crate::algebra::{ExprBindings, MonomialOrder, Poly, VarOrder};
use crate::ir::presentation::{
    ComparisonPair, CoordValue, OperationDecl, PhaseDecl, StateComparison, TranslatedStep,
    TranslatedWord, WordTranslation,
};
use crate::ir::result::SilenceReason;
use crate::ir::term::PolyExpr;
use crate::solver::common_format::substitute_presentation;
use crate::solver::preservation::{map_algebra_silence, substitute_poly_expr};
use num_bigint::BigUint;
use std::collections::BTreeMap;

pub type FormattedRestoredMaps = (
    BTreeMap<String, BTreeMap<String, String>>,
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, BTreeMap<String, String>>,
    BTreeMap<String, Vec<String>>,
);

pub fn substitute_comparison_pair(
    pair: &ComparisonPair,
    param_subst: &BTreeMap<String, PolyExpr>,
) -> ComparisonPair {
    let empty = BTreeMap::new();
    ComparisonPair {
        before: substitute_presentation(&pair.before, param_subst),
        after: substitute_presentation(&pair.after, param_subst),
        state_comparisons: pair
            .state_comparisons
            .iter()
            .map(|sc| StateComparison {
                after_phase: sc.after_phase.clone(),
                before_phase: sc.before_phase.clone(),
                map: sc
                    .map
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            substitute_poly_expr(v, &empty, &empty, param_subst),
                        )
                    })
                    .collect(),
                provenance: sc.provenance.clone(),
            })
            .collect(),
        word_translation: WordTranslation {
            entries: pair
                .word_translation
                .entries
                .iter()
                .map(|tw| TranslatedWord {
                    after_operation: tw.after_operation.clone(),
                    steps: tw
                        .steps
                        .iter()
                        .map(|st| TranslatedStep {
                            before_operation: st.before_operation.clone(),
                            arg_exprs: st
                                .arg_exprs
                                .iter()
                                .map(|e| substitute_poly_expr(e, &empty, &empty, param_subst))
                                .collect(),
                        })
                        .collect(),
                    provenance: tw.provenance.clone(),
                })
                .collect(),
        },
    }
}

pub fn format_restored_pair_q(
    pair: &ComparisonPair,
    free_params: &[String],
) -> Result<FormattedRestoredMaps, SilenceReason> {
    format_restored_pair_with(pair, free_params, |expr, bind, order| {
        Ok(Poly::from_expr_q(expr, bind)
            .map_err(map_algebra_silence)?
            .display(order, MonomialOrder::Grevlex))
    })
}

pub fn format_restored_pair_z(
    pair: &ComparisonPair,
) -> Result<FormattedRestoredMaps, SilenceReason> {
    format_restored_pair_with(pair, &[], |expr, bind, order| {
        Ok(Poly::from_expr_z(expr, bind)
            .map_err(map_algebra_silence)?
            .display(order, MonomialOrder::Grevlex))
    })
}

pub fn format_restored_pair_fp(
    pair: &ComparisonPair,
    modulus: &BigUint,
) -> Result<FormattedRestoredMaps, SilenceReason> {
    format_restored_pair_with(pair, &[], |expr, bind, order| {
        Ok(Poly::from_expr_fp(expr, bind, modulus)
            .map_err(map_algebra_silence)?
            .display(order, MonomialOrder::Grevlex))
    })
}

fn format_restored_pair_with<F>(
    pair: &ComparisonPair,
    free_params: &[String],
    fmt_expr: F,
) -> Result<FormattedRestoredMaps, SilenceReason>
where
    F: Fn(&PolyExpr, &ExprBindings, &VarOrder) -> Result<String, SilenceReason>,
{
    let empty = BTreeMap::new();
    let phase_map: BTreeMap<&str, &PhaseDecl> = pair
        .after
        .phases
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let mut operations = BTreeMap::new();
    for op in &pair.after.operations {
        let src = *phase_map.get(op.source_phase.as_str()).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "after_source_phase_present".to_owned(),
                detail: format!("missing after phase `{}`", op.source_phase),
            }
        })?;
        let (state_vars, obs_map) = symbolic_and_observed(src);
        let arg_vars: Vec<String> = op.args.iter().map(|(a, _)| a.clone()).collect();
        let (order, bind) = ExprBindings::from_slices(&state_vars, &arg_vars, free_params)
            .map_err(map_algebra_silence)?;
        let mut updates = BTreeMap::new();
        for (coord, expr) in &op.updates {
            let sub = substitute_poly_expr(expr, &obs_map, &empty, &empty);
            updates.insert(coord.clone(), fmt_expr(&sub, &bind, &order)?);
        }
        operations.insert(op.name.clone(), updates);
    }

    let mut state_laws = BTreeMap::new();
    for ph in &pair.after.phases {
        let (state_vars, obs_map) = symbolic_and_observed(ph);
        let (order, bind) = ExprBindings::from_slices(&state_vars, &[], free_params)
            .map_err(map_algebra_silence)?;
        let mut laws = Vec::new();
        for l in &ph.state_laws {
            let sub = substitute_poly_expr(&l.polynomial, &obs_map, &empty, &empty);
            laws.push(fmt_expr(&sub, &bind, &order)?);
        }
        state_laws.insert(ph.name.clone(), laws);
    }

    let mut state_comparisons = BTreeMap::new();
    for sc in &pair.state_comparisons {
        let ph = *phase_map.get(sc.after_phase.as_str()).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "after_phase_present".to_owned(),
                detail: format!("missing after phase `{}`", sc.after_phase),
            }
        })?;
        let (state_vars, obs_map) = symbolic_and_observed(ph);
        let (order, bind) = ExprBindings::from_slices(&state_vars, &[], free_params)
            .map_err(map_algebra_silence)?;
        let mut comp = BTreeMap::new();
        for (coord, expr) in &sc.map {
            let sub = substitute_poly_expr(expr, &obs_map, &empty, &empty);
            comp.insert(coord.clone(), fmt_expr(&sub, &bind, &order)?);
        }
        state_comparisons.insert(sc.after_phase.clone(), comp);
    }

    let op_map: BTreeMap<&str, &OperationDecl> = pair
        .after
        .operations
        .iter()
        .map(|o| (o.name.as_str(), o))
        .collect();
    let mut word_translation = BTreeMap::new();
    for tw in &pair.word_translation.entries {
        let op = *op_map.get(tw.after_operation.as_str()).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "after_operation_present".to_owned(),
                detail: format!("missing after operation `{}`", tw.after_operation),
            }
        })?;
        let src = *phase_map.get(op.source_phase.as_str()).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "after_source_phase_present".to_owned(),
                detail: format!("missing after phase `{}`", op.source_phase),
            }
        })?;
        let (state_vars, obs_map) = symbolic_and_observed(src);
        let arg_vars: Vec<String> = op.args.iter().map(|(a, _)| a.clone()).collect();
        let (order, bind) = ExprBindings::from_slices(&state_vars, &arg_vars, free_params)
            .map_err(map_algebra_silence)?;
        let mut steps = Vec::new();
        for st in &tw.steps {
            let mut arg_strs = Vec::new();
            for ae in &st.arg_exprs {
                let sub = substitute_poly_expr(ae, &obs_map, &empty, &empty);
                arg_strs.push(fmt_expr(&sub, &bind, &order)?);
            }
            if arg_strs.is_empty() {
                steps.push(st.before_operation.clone());
            } else {
                steps.push(format!("{}({})", st.before_operation, arg_strs.join(", ")));
            }
        }
        word_translation.insert(tw.after_operation.clone(), steps);
    }

    Ok((operations, state_laws, state_comparisons, word_translation))
}

fn symbolic_and_observed(phase: &PhaseDecl) -> (Vec<String>, BTreeMap<String, PolyExpr>) {
    let mut symbolic = Vec::new();
    let mut observed = BTreeMap::new();
    for c in &phase.coords {
        match &c.value {
            CoordValue::Symbolic => symbolic.push(c.name.clone()),
            CoordValue::Observed(lit) => {
                observed.insert(c.name.clone(), PolyExpr::Const(lit.clone()));
            }
            CoordValue::Missing => {}
        }
    }
    (symbolic, observed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::presentation::{
        CoordDecl, LawKind, ObservationDecl, Presentation, SortDecl, StateLaw,
    };
    use crate::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
    use crate::ir::term::CoeffDomain;

    fn sample_src(tag: &str) -> Option<SourceRef> {
        Some(
            SourceRef::new(tag, OriginKind::StaticAnalysis).with_location(
                "src/test.rs",
                format!("src/{tag}.rs"),
                Some((10, 12)),
            ),
        )
    }

    fn sample_pres(name: &str, p_name: &str) -> Presentation {
        Presentation {
            name: name.to_owned(),
            coeff_domain: CoeffDomain::Q,
            sorts: vec![SortDecl {
                name: "S".to_owned(),
                rank: 1,
                coeff_domain: CoeffDomain::Q,
                provenance: sample_src("sort"),
            }],
            phases: vec![PhaseDecl {
                name: "P".to_owned(),
                coords: vec![CoordDecl::symbolic("x", "S")],
                state_laws: vec![StateLaw {
                    name: "sl".to_owned(),
                    kind: LawKind::Semantic,
                    polynomial: PolyExpr::state("x") - PolyExpr::param(p_name),
                    provenance: sample_src("sl"),
                }],
                provenance: sample_src("phase"),
            }],
            operations: vec![OperationDecl {
                name: "step".to_owned(),
                source_phase: "P".to_owned(),
                target_phase: "P".to_owned(),
                args: vec![("a".to_owned(), "S".to_owned())],
                domain_laws: vec![StateLaw {
                    name: "dl".to_owned(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::arg("a") - PolyExpr::param(p_name),
                    provenance: sample_src("dl"),
                }],
                updates: BTreeMap::from([(
                    "x".to_owned(),
                    PolyExpr::state("x") + PolyExpr::param(p_name),
                )]),
                provenance: sample_src("op"),
            }],
            observations: vec![ObservationDecl {
                name: "obs".to_owned(),
                phase: "P".to_owned(),
                components: vec![PolyExpr::state("x") * PolyExpr::param(p_name)],
                provenance: sample_src("obs"),
            }],
            provenance: Provenance::new(
                vec![SourceRef::new(name, OriginKind::StaticAnalysis)],
                vec![MathClause::G139P0P1],
            ),
        }
    }

    #[test]
    fn substitute_comparison_pair_matches_substitute_presentation() {
        let pair = ComparisonPair {
            before: sample_pres("before", "k"),
            after: sample_pres("after", "k"),
            state_comparisons: vec![StateComparison {
                after_phase: "P".to_owned(),
                before_phase: "P".to_owned(),
                map: BTreeMap::from([(
                    "x".to_owned(),
                    PolyExpr::state("x") + PolyExpr::param("k"),
                )]),
                provenance: sample_src("sc"),
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "step".to_owned(),
                    steps: vec![TranslatedStep {
                        before_operation: "step".to_owned(),
                        arg_exprs: vec![PolyExpr::arg("a") + PolyExpr::param("k")],
                    }],
                    provenance: sample_src("wt"),
                }],
            },
        };
        let subst = BTreeMap::from([("k".to_owned(), PolyExpr::int(7))]);

        let actual = substitute_comparison_pair(&pair, &subst);
        let expected_before = substitute_presentation(&pair.before, &subst);
        let expected_after = substitute_presentation(&pair.after, &subst);

        assert_eq!(actual.before, expected_before);
        assert_eq!(actual.after, expected_after);
        assert_eq!(actual.before.provenance, pair.before.provenance);
        assert_eq!(actual.after.provenance, pair.after.provenance);
        assert_eq!(
            actual.before.phases[0].state_laws[0].provenance,
            pair.before.phases[0].state_laws[0].provenance
        );
        assert_eq!(
            actual.after.operations[0].domain_laws[0].provenance,
            pair.after.operations[0].domain_laws[0].provenance
        );
        assert_eq!(
            actual.state_comparisons[0].map["x"],
            PolyExpr::state("x") + PolyExpr::int(7)
        );
        assert_eq!(
            actual.word_translation.entries[0].steps[0].arg_exprs[0],
            PolyExpr::arg("a") + PolyExpr::int(7)
        );
    }
}
