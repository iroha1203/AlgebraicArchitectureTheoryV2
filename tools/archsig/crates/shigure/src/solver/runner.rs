//! 全 22 スライス共通の solver 入口実行枠組（`TaskRunner`・点集合域決定・上限遅延解決）。

use crate::ShigureLimits;
use crate::ir::change::PointDomain;
use crate::ir::provenance::{MathClause, Provenance, SourceRef};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::CoeffDomain;

/// `CoeffDomain` に対応する既定の `PointDomain` を導出する。
pub(crate) fn default_point_domain(domain: &CoeffDomain) -> PointDomain {
    match domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    }
}

/// 仕様上の未指定（`0`）を実行時の `active_limits` 既定値で遅延解決する。
#[inline]
pub(crate) fn resolve_limit(configured: usize, active_default: usize) -> usize {
    if configured == 0 {
        active_default
    } else {
        configured
    }
}

/// 22 タスクスライス共通の実行・適用条件・プロベナンス・結果集約ランナ。
pub(crate) struct TaskRunner {
    task_label: &'static str,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    origins: Vec<SourceRef>,
    clauses: Vec<MathClause>,
    checks: Vec<ApplicabilityCheck>,
    limits: ShigureLimits,
}

impl TaskRunner {
    pub fn new(
        task_label: &'static str,
        coeff_domain: CoeffDomain,
        point_domain: PointDomain,
        provenance: &Provenance,
    ) -> Self {
        Self {
            task_label,
            coeff_domain,
            point_domain,
            origins: provenance.origins.clone(),
            clauses: provenance.clauses.clone(),
            checks: Vec::new(),
            limits: crate::limits::active_limits(),
        }
    }

    pub fn with_default_point_domain(
        task_label: &'static str,
        coeff_domain: CoeffDomain,
        provenance: &Provenance,
    ) -> Self {
        let point_domain = default_point_domain(&coeff_domain);
        Self::new(task_label, coeff_domain, point_domain, provenance)
    }

    pub fn from_provenance(
        task_label: &'static str,
        coeff_domain: CoeffDomain,
        point_domain: PointDomain,
        provenance: Provenance,
    ) -> Self {
        Self {
            task_label,
            coeff_domain,
            point_domain,
            origins: provenance.origins,
            clauses: provenance.clauses,
            checks: Vec::new(),
            limits: crate::limits::active_limits(),
        }
    }

    pub fn with_empty_clauses(
        task_label: &'static str,
        coeff_domain: CoeffDomain,
        provenance: &Provenance,
    ) -> Self {
        let point_domain = default_point_domain(&coeff_domain);
        Self {
            task_label,
            coeff_domain,
            point_domain,
            origins: provenance.origins.clone(),
            clauses: Vec::new(),
            checks: Vec::new(),
            limits: crate::limits::active_limits(),
        }
    }

    pub fn point_domain(&self) -> &PointDomain {
        &self.point_domain
    }

    pub fn set_point_domain(&mut self, point_domain: PointDomain) {
        self.point_domain = point_domain;
    }

    pub fn checks_mut(&mut self) -> &mut Vec<ApplicabilityCheck> {
        &mut self.checks
    }

    pub fn checks_clauses_mut(&mut self) -> (&mut Vec<ApplicabilityCheck>, &mut Vec<MathClause>) {
        (&mut self.checks, &mut self.clauses)
    }

    pub fn limits(&self) -> &ShigureLimits {
        &self.limits
    }

    pub fn resolve_limit(
        &self,
        configured: usize,
        picker: impl FnOnce(&ShigureLimits) -> usize,
    ) -> usize {
        resolve_limit(configured, picker(&self.limits))
    }

    pub fn add_clause(&mut self, clause: MathClause) {
        if !self.clauses.contains(&clause) {
            self.clauses.push(clause);
        }
    }

    pub fn add_clauses(&mut self, clauses: impl IntoIterator<Item = MathClause>) {
        for clause in clauses {
            self.add_clause(clause);
        }
    }

    pub fn add_origins(&mut self, origins: impl IntoIterator<Item = SourceRef>) {
        for origin in origins {
            if !self.origins.contains(&origin) {
                self.origins.push(origin);
            }
        }
    }

    pub fn check_passed(&mut self, condition: impl Into<String>, clause: MathClause) {
        self.checks
            .push(ApplicabilityCheck::passed(condition, clause));
    }

    pub fn check_failed(
        &mut self,
        condition: impl Into<String>,
        clause: MathClause,
        detail: impl Into<String>,
    ) {
        self.checks
            .push(ApplicabilityCheck::failed(condition, clause, detail));
    }

    pub fn pass(&mut self, condition: impl Into<String>, clause: MathClause) {
        self.add_clause(clause);
        self.check_passed(condition, clause);
    }

    pub fn fail(
        &mut self,
        condition: impl Into<String>,
        clause: MathClause,
        detail: impl Into<String>,
    ) {
        self.add_clause(clause);
        self.check_failed(condition, clause, detail);
    }

    pub fn check_cancelled(&self) -> Result<(), SilenceReason> {
        crate::control::check_cancelled_silence(self.task_label)
    }

    pub fn require_observed(
        &mut self,
        slots: &[String],
        clause: MathClause,
    ) -> Result<(), SilenceReason> {
        if !slots.is_empty() {
            self.check_failed(
                "unobserved_slots_absent",
                clause,
                format!("unobserved slots present: {}", slots.join(", ")),
            );
            return Err(SilenceReason::UnobservedDependency {
                slots: slots.to_vec(),
            });
        }
        self.check_passed("unobserved_slots_absent", clause);
        Ok(())
    }

    pub fn run(
        mut self,
        body: impl FnOnce(&mut Self) -> Result<(Verdict, SolverDetail), SilenceReason>,
    ) -> SolverOutcome {
        if let Err(reason) = self.check_cancelled() {
            return self.undetermined(reason);
        }
        match body(&mut self) {
            Ok((verdict, detail)) => self.finish(verdict, detail),
            Err(reason) => self.undetermined(reason),
        }
    }

    pub fn finish(self, verdict: Verdict, detail: SolverDetail) -> SolverOutcome {
        SolverOutcome::empty_fields(
            verdict,
            self.coeff_domain,
            self.point_domain,
            self.checks,
            Provenance::new(self.origins, self.clauses),
        )
        .with_detail(detail)
    }

    pub fn finish_with(
        self,
        verdict: Verdict,
        detail: SolverDetail,
        customize: impl FnOnce(&mut SolverOutcome),
    ) -> SolverOutcome {
        let mut outcome = self.finish(verdict, detail);
        customize(&mut outcome);
        outcome
    }

    pub fn undetermined(self, reason: SilenceReason) -> SolverOutcome {
        self.finish(Verdict::Undetermined(reason), SolverDetail::None)
    }

    pub fn undetermined_with_detail(
        self,
        reason: SilenceReason,
        detail: SolverDetail,
    ) -> SolverOutcome {
        self.finish(Verdict::Undetermined(reason), detail)
    }

    pub fn into_parts(
        self,
    ) -> (
        PointDomain,
        ShigureLimits,
        Vec<ApplicabilityCheck>,
        Provenance,
    ) {
        (
            self.point_domain,
            self.limits,
            self.checks,
            Provenance::new(self.origins, self.clauses),
        )
    }
}

#[cfg(test)]
mod tests {
    use crate::ShigureLimits;
    use crate::ir::hankel::{
        HankelLawKind, HankelLawSpec, HankelLawTermSpec, HankelOpSpec, HankelSortSpec,
        HankelTaskSpec, validate_hankel_task,
    };
    use crate::ir::int_obs::{IntObsComplexSpec, IntObsTaskSpec, validate_int_obs_task};
    use crate::ir::migration_plan::{
        MigrationPlanTaskSpec, NamedBridgesSpec, validate_migration_plan_task,
    };
    use crate::ir::multi_lift::{
        MultiLiftLawSpec, MultiLiftNamedVecSpec, MultiLiftTaskSpec, MultiLiftTripleSpec,
        validate_multi_lift_task,
    };
    use crate::ir::multisource::{
        MultisourceTaskSpec, SourcePresentationSpec, validate_multisource_task,
    };
    use crate::ir::occurrence::{OccurrenceSortSpec, OccurrenceTaskSpec, validate_occurrence_task};
    use crate::ir::open_repair::{
        InternalReplaceSpec, InternalSideSpec, OpenRepairLawSpec, OpenRepairScopeSpec,
        OpenRepairTaskSpec, validate_open_repair_task,
    };
    use crate::ir::partial::{
        FinitePartialPresentation, PartialRepresentation, PartialSlotDecl, PartialTaskSpec,
        validate_partial_task,
    };
    use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
    use crate::ir::result::{SilenceReason, Verdict};
    use crate::ir::revision::{
        RevisionCoordSpec, RevisionKind, RevisionSideSpec, RevisionTaskSpec, validate_revision_task,
    };
    use crate::ir::safe_scheme::{
        SafeSchemeLawSpec, SafeSchemeTaskSpec, validate_safe_scheme_task,
    };
    use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
    use crate::ir::validate::ValidationError;
    use crate::limits::with_active_limits;
    use crate::solver::{
        solve_multisource_task, solve_occurrence_task, solve_partial_task, solve_revision_task,
    };
    use num_bigint::BigUint;
    use std::collections::BTreeMap;

    fn valid_prov() -> Provenance {
        Provenance::new(
            vec![SourceRef::new("o1", OriginKind::StaticAnalysis)],
            Vec::new(),
        )
    }

    fn bad_prov() -> Provenance {
        Provenance::new(
            vec![SourceRef::new("", OriginKind::StaticAnalysis)],
            Vec::new(),
        )
    }

    #[test]
    fn late_slices_and_migration_plan_reject_composite_fp_undeclared_vars_and_bad_source_ref() {
        let comp4 = CoeffDomain::Fp(BigUint::from(4u32));
        let comp9 = CoeffDomain::Fp(BigUint::from(9u32));

        // 1. hankel: composite Fp(4) and bad SourceRef
        let base_hankel = || HankelTaskSpec {
            name: "H".into(),
            coeff_domain: CoeffDomain::Q,
            unobserved_slots: Vec::new(),
            nonlinear_out_of_scope: false,
            sorts: vec![HankelSortSpec {
                name: "S".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            }],
            ops: vec![HankelOpSpec {
                name: "f".into(),
                src: "S".into(),
                dst: "S".into(),
            }],
            laws: vec![HankelLawSpec {
                name: "l".into(),
                kind: HankelLawKind::State,
                src: "S".into(),
                dst: "S".into(),
                terms: vec![HankelLawTermSpec {
                    negated: false,
                    coeff: ScalarLit::rat(1, 1).unwrap(),
                    path: vec!["f".into()],
                }],
            }],
            hankel_table: None,
            minimality_check: None,
            compare_realizations: None,
        };
        let mut h_fp4 = base_hankel();
        h_fp4.coeff_domain = comp4.clone();
        assert!(matches!(
            validate_hankel_task(h_fp4, valid_prov()),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_hankel_task(base_hankel(), bad_prov()),
            Err(ValidationError::EmptyName { .. })
        ));

        // 2. int_obs: composite Fp(9) and bad SourceRef
        let base_int_obs = || IntObsTaskSpec {
            name: "I".into(),
            coeff_domain: CoeffDomain::Z,
            unobserved_slots: Vec::new(),
            complex: IntObsComplexSpec {
                name: "C".into(),
                dims: vec![1],
                diffs: BTreeMap::new(),
            },
            target_complex: None,
            repair_check: None,
            zero_reflection: None,
            period_bound: None,
        };
        let mut io_fp9 = base_int_obs();
        io_fp9.coeff_domain = comp9.clone();
        assert!(matches!(
            validate_int_obs_task(io_fp9, valid_prov()),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_int_obs_task(base_int_obs(), bad_prov()),
            Err(ValidationError::EmptyName { .. })
        ));

        // 3. multi_lift: composite Fp(4), bad SourceRef, undeclared PolyExpr var
        let base_ml = |domain: CoeffDomain, var: &str, prov: Provenance| MultiLiftTaskSpec {
            name: "ML".into(),
            coeff_domain: domain,
            provenance: prov,
            triple_lift: Some(MultiLiftTripleSpec {
                vars: vec!["x".into()],
                laws: vec![MultiLiftLawSpec {
                    name: "l".into(),
                    poly: PolyExpr::state(var),
                }],
                base_point: BTreeMap::from([("x".into(), ScalarLit::rat(0, 1).unwrap())]),
                directions: vec![
                    MultiLiftNamedVecSpec {
                        id: "d1".into(),
                        values: BTreeMap::from([("x".into(), ScalarLit::rat(1, 1).unwrap())]),
                    },
                    MultiLiftNamedVecSpec {
                        id: "d2".into(),
                        values: BTreeMap::from([("x".into(), ScalarLit::rat(0, 1).unwrap())]),
                    },
                ],
            }),
            nonabelian_overlap: None,
            future_req: None,
            unobserved_slots: vec![],
        };
        assert!(matches!(
            validate_multi_lift_task(base_ml(comp4.clone(), "x", valid_prov())),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_multi_lift_task(base_ml(CoeffDomain::Q, "x", bad_prov())),
            Err(ValidationError::EmptyName { .. })
        ));
        assert!(matches!(
            validate_multi_lift_task(base_ml(CoeffDomain::Q, "undeclared_v", valid_prov())),
            Err(ValidationError::UnknownRef { .. })
        ));

        // 4. safe_scheme: composite Fp(4), bad SourceRef, undeclared PolyExpr var
        let base_ss = |domain: CoeffDomain, var: &str, prov: Provenance| SafeSchemeTaskSpec {
            name: "SS".into(),
            coeff_domain: domain,
            provenance: prov,
            vars: vec!["x".into()],
            laws: vec![SafeSchemeLawSpec {
                name: "l".into(),
                poly: PolyExpr::state(var),
            }],
            operations: vec![],
            control_locations: vec![],
            control_transitions: vec![],
            initial_states: vec![],
            dual_states: vec![],
            unobserved_slots: vec![],
        };
        assert!(matches!(
            validate_safe_scheme_task(base_ss(comp4.clone(), "x", valid_prov())),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_safe_scheme_task(base_ss(CoeffDomain::Q, "x", bad_prov())),
            Err(ValidationError::EmptyName { .. })
        ));
        assert!(matches!(
            validate_safe_scheme_task(base_ss(CoeffDomain::Q, "undeclared_v", valid_prov())),
            Err(ValidationError::UnknownRef { .. })
        ));

        // 5. open_repair: composite Fp(9), bad SourceRef, undeclared PolyExpr var
        let base_or = |domain: CoeffDomain, var: &str, prov: Provenance| OpenRepairTaskSpec {
            name: "OR".into(),
            coeff_domain: domain,
            provenance: prov,
            closed_impossibility: None,
            internal_replace: Some(InternalReplaceSpec {
                shared_vars: vec!["z".into()],
                shared_candidates: vec![],
                external_vars: vec![],
                nonlinear_out_of_scope: false,
                before_side: InternalSideSpec {
                    internal_vars: vec![],
                    internal_candidates: vec![],
                    laws: vec![OpenRepairLawSpec {
                        name: "l".into(),
                        poly: PolyExpr::state(var),
                    }],
                },
                after_side: InternalSideSpec {
                    internal_vars: vec![],
                    internal_candidates: vec![],
                    laws: vec![],
                },
                scopes: vec![OpenRepairScopeSpec {
                    name: "s".into(),
                    shared_allowed: vec![],
                    before_allowed: vec![],
                    after_allowed: vec![],
                }],
                subdivision: None,
                strict_iso: None,
            }),
            unobserved_slots: vec![],
        };
        assert!(matches!(
            validate_open_repair_task(base_or(comp9, "z", valid_prov())),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_open_repair_task(base_or(CoeffDomain::Q, "z", bad_prov())),
            Err(ValidationError::EmptyName { .. })
        ));
        assert!(matches!(
            validate_open_repair_task(base_or(CoeffDomain::Q, "undeclared_v", valid_prov())),
            Err(ValidationError::UnknownRef { .. })
        ));

        // 6. migration_plan: composite Fp(4) and bad SourceRef
        let base_mp = |domain: CoeffDomain, prov: Provenance| MigrationPlanTaskSpec {
            name: "MP".into(),
            coeff_domain: domain,
            named_bridges: Some(NamedBridgesSpec {
                vertices: vec!["v0".into()],
                edges: vec![],
                max_width: Some(1),
                bridge_budget: None,
                fixed_stages: None,
            }),
            state_graph: None,
            tree_groupoid: None,
            unbounded_paths: false,
            infinite_candidates: false,
            provenance: prov,
            undeclared_unobserved_slots: vec![],
        };
        assert!(matches!(
            validate_migration_plan_task(base_mp(comp4, valid_prov())),
            Err(ValidationError::InvalidPrimeModulus { .. })
        ));
        assert!(matches!(
            validate_migration_plan_task(base_mp(CoeffDomain::Z, bad_prov())),
            Err(ValidationError::EmptyName { .. })
        ));
    }

    #[test]
    fn late_tls_limit_resolution_uses_solve_time_active_limits() {
        // Validate all 4 tasks OUTSIDE with_active_limits (configuring 0 = inherit active_limits).
        let partial_checked = validate_partial_task(PartialTaskSpec {
            name: "p_tls".into(),
            representation: PartialRepresentation::FiniteTable(FinitePartialPresentation {
                sorts: BTreeMap::from([("V".into(), vec!["0".into(), "1".into()])]),
                operations: vec![],
                relations: vec![],
                slots: vec![
                    PartialSlotDecl {
                        name: "s1".into(),
                        sort: "V".into(),
                        domain_values: vec!["0".into(), "1".into()],
                    },
                    PartialSlotDecl {
                        name: "s2".into(),
                        sort: "V".into(),
                        domain_values: vec!["0".into(), "1".into()],
                    },
                ],
                background_constraints: vec![],
                records: vec![],
                max_completions: 0,
            }),
            eval_laws: vec![],
            quantifier_spec: None,
            open_domain: None,
            provenance: valid_prov(),
            undeclared_unobserved_slots: vec![],
        })
        .expect("partial validates with max_completions=0");

        let revision_checked = validate_revision_task(RevisionTaskSpec {
            name: "r_tls".into(),
            kind: RevisionKind::Extension,
            coeff_domain: CoeffDomain::Z,
            coords: vec![
                RevisionCoordSpec {
                    id: "x".into(),
                    domain_values: vec![ScalarLit::int(0), ScalarLit::int(1)],
                },
                RevisionCoordSpec {
                    id: "y".into(),
                    domain_values: vec![ScalarLit::int(0), ScalarLit::int(1)],
                },
            ],
            shared_constraints: vec![],
            before: RevisionSideSpec {
                assignments: BTreeMap::new(),
                extra_constraints: vec![],
            },
            after: RevisionSideSpec {
                assignments: BTreeMap::new(),
                extra_constraints: vec![],
            },
            explicit_delta_coords: vec![],
            probes: vec![],
            snf_spec: None,
            max_completions: 0,
            provenance: valid_prov(),
            undeclared_unobserved_slots: vec![],
        })
        .expect("revision validates with max_completions=0");

        let occurrence_checked = validate_occurrence_task(OccurrenceTaskSpec {
            name: "o_tls".into(),
            sorts: vec![OccurrenceSortSpec {
                name: "S".into(),
                elements: vec!["a".into(), "b".into(), "c".into(), "d".into()],
                is_fixed_value: false,
            }],
            operations: vec![],
            relations: vec![],
            identity_requests: vec![],
            op_records: vec![],
            pred_records: vec![],
            base_readings: vec![],
            context_closed_17_5: false,
            explicit_contexts: vec![],
            preserve_full_domains: vec![],
            initial_readouts: vec![],
            provenance: valid_prov(),
            max_congruence_steps: 0,
            max_partitions: 0,
            undeclared_unobserved_slots: vec![],
        })
        .expect("occurrence validates with max_partitions=0");

        let multisource_checked = validate_multisource_task(MultisourceTaskSpec {
            name: "m_tls".into(),
            coeff_domain: CoeffDomain::Z,
            coords: vec![RevisionCoordSpec {
                id: "y".into(),
                domain_values: vec![ScalarLit::int(0), ScalarLit::int(1), ScalarLit::int(2)],
            }],
            background_constraints: vec![],
            sources: (0..3)
                .map(|i| SourcePresentationSpec {
                    source_id: format!("s{i}"),
                    origin: SourceRef::new(format!("src_{i}"), OriginKind::StaticAnalysis),
                    assignments: BTreeMap::new(),
                    forbidden_values: vec![("y".into(), ScalarLit::int(i))],
                    extra_constraints: vec![],
                })
                .collect(),
            support_goal: None,
            max_sources_subset_steps: 0,
            max_results: 0,
            provenance: valid_prov(),
            undeclared_unobserved_slots: vec![],
        })
        .expect("multisource validates with max_sources_subset_steps=0");

        let tight = ShigureLimits {
            max_completions: 1,
            max_revision_completions: 1,
            max_set_partitions: 1,
            max_hitting_set_steps: 1,
            ..ShigureLimits::default()
        };

        with_active_limits(&tight, || {
            let p_out = solve_partial_task(&partial_checked);
            assert!(
                matches!(
                    p_out.verdict,
                    Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
                        ref limit_name,
                        limit: 1,
                        ..
                    }) if limit_name == "max_completions"
                ),
                "unexpected partial outcome: {p_out:?}"
            );

            let r_out = solve_revision_task(&revision_checked);
            assert!(
                matches!(
                    r_out.verdict,
                    Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
                        ref limit_name,
                        limit: 1,
                        ..
                    }) if limit_name == "max_revision_completions"
                ),
                "unexpected revision outcome: {r_out:?}"
            );

            let o_out = solve_occurrence_task(&occurrence_checked);
            assert!(
                matches!(
                    o_out.verdict,
                    Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
                        ref limit_name,
                        limit: 1,
                        ..
                    }) if limit_name == "max_set_partitions"
                ),
                "unexpected occurrence outcome: {o_out:?}"
            );

            let m_out = solve_multisource_task(&multisource_checked);
            assert!(
                matches!(
                    m_out.verdict,
                    Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
                        ref limit_name,
                        limit: 1,
                        ..
                    }) if limit_name == "max_hitting_set_steps"
                ),
                "unexpected multisource outcome: {m_out:?}"
            );
        });
    }
}
