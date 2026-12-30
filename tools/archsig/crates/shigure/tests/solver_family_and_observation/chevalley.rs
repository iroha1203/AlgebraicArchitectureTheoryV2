//! `shigure_chevalley` ソルバの単体テスト（AC4・AC6・D6 射影・Chevalley 四分類・W5・W6）。

use archsig_shigure::ir::change::{NamedPoly, PointDomain};
use archsig_shigure::ir::family::{
    CandidateFamilySpec, CandidateMember, CandidateSpace, FamilySpec, GoodnessKind, GoodnessSpec,
    RealizationFamilySpec, RealizationSpace,
};
use archsig_shigure::ir::presentation::CoordValue;
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::robustness::{
    CandidateSelector, CheckedChevalleyTask, ChevalleyTaskSpec, RationalFiberProbe,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solver::solve_chevalley_task;
use std::collections::BTreeMap;

fn src(id: &str, kind: OriginKind) -> SourceRef {
    SourceRef::new(id, kind)
}

fn q(n: i64) -> ScalarLit {
    ScalarLit::rat(n, 1).expect("integer rational")
}

#[test]
fn chevalley_d6_hyperbola_existential_projection_exposes_open_locus_not_closure() {
    // Existential goodness: exists y such that x * y - 1 = 0 => image over u = x is D(x) (x invertible),
    // never closure A^1. At x = 0 fiber is empty; for all x != 0 fiber is non-empty.
    let fam = FamilySpec {
        name: "Hyperbola".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "U".to_owned(),
            u_vars: vec!["x".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![],
                is_raw_candidate: false,
                origin: src("hyp-u", OriginKind::StaticAnalysis),
            },
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec!["c".to_owned()],
            pi: vec![],
            space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "c_any".to_owned(),
                assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(0)))]),
                origin: src("c-any", OriginKind::HumanAdopted),
            }]),
        },
        goodness: GoodnessSpec::Existential {
            witness_vars: vec!["y".to_owned()],
            equations: vec![NamedPoly::new(
                "hyp",
                PolyExpr::diff(
                    PolyExpr::prod(PolyExpr::param("x"), PolyExpr::param("y")),
                    PolyExpr::rat(1, 1).unwrap(),
                ),
            )],
            invertibles: vec![],
            preservation: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let task = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "chev_hyp".to_owned(),
        family: fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![],
        check_global_regular_section: false,
        check_universal_ring: false,
        provenance: Provenance::new(vec![], vec![MathClause::G141D6, MathClause::G141D7]),
    })
    .unwrap();

    let out = solve_chevalley_task(&task);
    // At x = 0, candidate c=0 fails; at x = 1, candidate c=0 passes -> mixed!
    assert_eq!(out.verdict, Verdict::Refuted);
    let det = out.chevalley().expect("chevalley detail");
    assert_eq!(det.goodness_kind, GoodnessKind::Existential);
    let eff = det
        .effective_image_e
        .as_ref()
        .expect("existential effective image");
    assert!(!eff.is_empty);
    // Effective image E equals open locus D(x) (c = 0, x != 0), never A^1 closure.
    assert!(
        eff.strata
            .iter()
            .any(|(eqs, invs)| eqs == &vec!["c".to_owned()] && invs == &vec!["x".to_owned()]),
        "expected exact open stratum ([\"c\"], [\"x\"]), got {:?}",
        eff.strata
    );
    assert!(!det.mixed.is_empty);
    assert!(det.robust_all_pass.is_empty);
    assert!(det.all_fail.is_empty);
    assert!(det.empty_realizations.is_empty);
    let mw = det.mixed_witness_pair.as_ref().expect("mixed witness pair");
    assert!(mw.pass_witness.passed);
    assert_ne!(
        mw.pass_witness
            .realization
            .assignments
            .get("x")
            .map(String::as_str),
        Some("0")
    );
    assert!(!mw.fail_witness.passed);
    assert_eq!(
        mw.fail_witness
            .realization
            .assignments
            .get("x")
            .map(String::as_str),
        Some("0")
    );
}

#[test]
fn chevalley_w5_etale_cover_and_w6_geometric_vs_universal_ring_contrast() {
    // W5: z^2 = t on G_m (t invertible). Geometric E_exists is valid on ALL of G_m (kbar points),
    // yet at rational probe t = 2 over Q the fiber has NO Q-points, and global regular section over k[t, t^-1] fails!
    let t = PolyExpr::param("t");
    let z = PolyExpr::param("z");
    let w5_fam = FamilySpec {
        name: "W5Gm".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "Gm".to_owned(),
            u_vars: vec!["t".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![NamedPoly::new("t_unit", t.clone())],
                is_raw_candidate: false,
                origin: src("w5-gm", OriginKind::StaticAnalysis),
            },
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec!["c".to_owned()],
            pi: vec![],
            space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "c0".to_owned(),
                assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(0)))]),
                origin: src("w5-c0", OriginKind::HumanAdopted),
            }]),
        },
        goodness: GoodnessSpec::Existential {
            witness_vars: vec!["z".to_owned()],
            equations: vec![NamedPoly::new(
                "cover",
                PolyExpr::diff(PolyExpr::pow(z, 2), t),
            )],
            invertibles: vec![],
            preservation: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let w5_task = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "w5_chev".to_owned(),
        family: w5_fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![
            RationalFiberProbe {
                name: "t_eq_4".to_owned(),
                u_assignments: BTreeMap::from([("t".to_owned(), q(4))]),
                c_assignments: BTreeMap::from([("c".to_owned(), q(0))]),
            },
            RationalFiberProbe {
                name: "t_eq_2".to_owned(),
                u_assignments: BTreeMap::from([("t".to_owned(), q(2))]),
                c_assignments: BTreeMap::from([("c".to_owned(), q(0))]),
            },
        ],
        check_global_regular_section: true,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();

    let w5_out = solve_chevalley_task(&w5_task);
    assert_eq!(w5_out.verdict, Verdict::Established);
    let w5_det = w5_out.chevalley().expect("W5 detail");
    assert!(!w5_det.robust_all_pass.is_empty);
    assert!(w5_det.all_fail.is_empty);
    assert!(w5_det.mixed.is_empty);
    assert_eq!(w5_det.rational_fiber_probes.len(), 2);
    assert_eq!(
        w5_det.rational_fiber_probes[0].verdict,
        Verdict::Established
    );
    let rw_4 = w5_det.rational_fiber_probes[0]
        .rational_witness
        .as_ref()
        .and_then(|m| m.get("z"))
        .map(String::as_str);
    assert!(matches!(rw_4, Some("2" | "-2")));
    assert_eq!(w5_det.rational_fiber_probes[1].verdict, Verdict::Refuted);
    assert!(
        w5_det.rational_fiber_probes[1]
            .detail
            .contains("Rational Root Theorem")
    );
    let gsec = w5_det
        .global_regular_section
        .as_ref()
        .expect("global regular section check");
    assert_eq!(gsec.exists, Some(false));
    assert!(
        gsec.obstruction_detail
            .as_deref()
            .unwrap_or("")
            .contains("2*n = 1")
    );

    // W6: nilpotent fiber (rho - 1)^2 = 0 with goodness rho - 1 = 0
    // Chevalley sees `robust_all_pass` over closed points (kbar), YET `universal_ring_contrast` is `stable == Some(false)`!
    let rho_m1 = PolyExpr::diff(PolyExpr::param("rho"), PolyExpr::rat(1, 1).unwrap());
    let w6_fam = FamilySpec {
        name: "W6Contrast".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "U".to_owned(),
            u_vars: vec!["rho".to_owned()],
            b_vars: vec!["b".to_owned()],
            reading_q: vec![PolyExpr::pow(rho_m1.clone(), 2)],
            space: RealizationSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![],
                is_raw_candidate: false,
                origin: src("w6-u", OriginKind::StaticAnalysis),
            },
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec!["c".to_owned()],
            pi: vec![PolyExpr::param("c")],
            space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "c0".to_owned(),
                assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(0)))]),
                origin: src("w6-c0", OriginKind::HumanAdopted),
            }]),
        },
        goodness: GoodnessSpec::Direct {
            equations: vec![NamedPoly::new("unipotent_trivial", rho_m1)],
            invertibles: vec![],
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let w6_task = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "w6_chev".to_owned(),
        family: w6_fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: Some(vec![q(0)]),
        designated_candidate: Some(CandidateSelector::ById("c0".to_owned())),
        rational_fiber_probes: vec![],
        check_global_regular_section: false,
        check_universal_ring: true,
        provenance: Provenance::default(),
    })
    .unwrap();
    let w6_out = solve_chevalley_task(&w6_task);
    assert_eq!(w6_out.verdict, Verdict::Established);
    let w6_det = w6_out.chevalley().expect("W6 chevalley");
    assert_eq!(
        w6_det.designated_candidate_class.as_deref(),
        Some("robust_all_pass")
    );
    let uc = w6_det
        .universal_ring_contrast
        .as_ref()
        .expect("universal contrast");
    assert_eq!(uc.stable, Some(false));
    assert!(uc.dual_number_counterexample.is_some());
}

#[test]
fn chevalley_silences_on_unobserved_slot() {
    let fam = FamilySpec {
        name: "UnobsChev".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "U".to_owned(),
            u_vars: vec!["u".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::FiniteMembers(vec![
                archsig_shigure::ir::family::RealizationMember {
                    id: "u0".to_owned(),
                    assignments: BTreeMap::from([("u".to_owned(), CoordValue::Missing)]),
                    is_raw_candidate: false,
                    presentation: None,
                    origin: src("u0", OriginKind::StaticAnalysis),
                },
            ]),
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec!["c".to_owned()],
            pi: vec![],
            space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "c0".to_owned(),
                assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(0)))]),
                origin: src("c0", OriginKind::HumanAdopted),
            }]),
        },
        goodness: GoodnessSpec::Direct {
            equations: vec![],
            invertibles: vec![],
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let task = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "unobs".to_owned(),
        family: fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![],
        check_global_regular_section: false,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    let out = solve_chevalley_task(&task);
    assert!(matches!(
        out.verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));
}

#[test]
fn chevalley_m1_m2_m4_m7_review_regressions() {
    use archsig_shigure::ir::family::{RawSequenceCheck, RealizationMember};
    use archsig_shigure::ir::presentation::{
        CoordDecl, ObservationDecl, OperationDecl, PhaseDecl, Presentation, SortDecl,
    };

    // 1. M1 + W5 fixed candidate z0 on G_m:
    //    (a) probe outside G_m (t = 0 violates t invertible) must be Refuted, never Established (z=0)!
    //    (b) fixed candidate z0 = 2 on G_m is mixed (passes t=4, fails otherwise).
    //    (c) unconstrained 1D z != 0 probe chooses verified nonzero z (never "0").
    let t = PolyExpr::param("t");
    let z = PolyExpr::param("z");
    let w5_fixed_fam = FamilySpec {
        name: "W5Fixed".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "Gm".to_owned(),
            u_vars: vec!["t".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![NamedPoly::new("t_unit", t.clone())],
                is_raw_candidate: false,
                origin: src("w5-gm", OriginKind::StaticAnalysis),
            },
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec!["z0".to_owned()],
            pi: vec![],
            space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "z_fixed".to_owned(),
                assignments: BTreeMap::from([("z0".to_owned(), CoordValue::Observed(q(2)))]),
                origin: src("z2", OriginKind::HumanAdopted),
            }]),
        },
        goodness: GoodnessSpec::Direct {
            equations: vec![NamedPoly::new(
                "cover_at_z0",
                PolyExpr::diff(PolyExpr::pow(PolyExpr::param("z0"), 2), t.clone()),
            )],
            invertibles: vec![],
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let t_w5_fix = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "w5_fixed".to_owned(),
        family: w5_fixed_fam.clone(),
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: Some(CandidateSelector::ById("z_fixed".to_owned())),
        rational_fiber_probes: vec![RationalFiberProbe {
            name: "outside_gm_t0".to_owned(),
            u_assignments: BTreeMap::from([("t".to_owned(), q(0))]),
            c_assignments: BTreeMap::new(),
        }],
        check_global_regular_section: true,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    let o_w5_fix = solve_chevalley_task(&t_w5_fix);
    assert_eq!(o_w5_fix.verdict, Verdict::Refuted);
    let det_f = o_w5_fix.chevalley().cloned().unwrap();
    assert_eq!(det_f.designated_candidate_class.as_deref(), Some("mixed"));
    assert_eq!(det_f.rational_fiber_probes[0].verdict, Verdict::Refuted);

    // 2. M1 unconstrained 1D z != 0 probe must never return z = "0"
    let inv_only_fam = FamilySpec {
        name: "InvOnly1D".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "U".to_owned(),
            u_vars: vec!["t".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![],
                is_raw_candidate: false,
                origin: src("u", OriginKind::StaticAnalysis),
            },
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec![],
            pi: vec![],
            space: CandidateSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![],
                origin: src("c", OriginKind::StaticAnalysis),
            },
        },
        goodness: GoodnessSpec::Existential {
            witness_vars: vec!["z".to_owned()],
            equations: vec![],
            invertibles: vec![NamedPoly::new("z_nz", z)],
            preservation: None,
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let t_inv = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "inv1d".to_owned(),
        family: inv_only_fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![RationalFiberProbe {
            name: "p1".to_owned(),
            u_assignments: BTreeMap::from([("t".to_owned(), q(1))]),
            c_assignments: BTreeMap::new(),
        }],
        check_global_regular_section: false,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    let o_inv = solve_chevalley_task(&t_inv);
    assert_eq!(o_inv.verdict, Verdict::Established);
    let p_res = &o_inv.chevalley().cloned().unwrap().rational_fiber_probes[0];
    assert_eq!(p_res.verdict, Verdict::Established);
    assert_ne!(
        p_res
            .rational_witness
            .as_ref()
            .and_then(|w| w.get("z"))
            .map(String::as_str),
        Some("0")
    );

    // 3. M2: Closed curve V(t - 4) where z^2 = t HAS section z = 2 must return exists: None (ApplicabilityConditionNotMet)
    let mut closed_v_fam = w5_fixed_fam;
    closed_v_fam.realizations.space = RealizationSpace::PolynomialScheme {
        equations: vec![NamedPoly::new(
            "t4",
            PolyExpr::diff(t, PolyExpr::rat(4, 1).unwrap()),
        )],
        invertibles: vec![],
        is_raw_candidate: false,
        origin: src("v4", OriginKind::StaticAnalysis),
    };
    let t_closed_v = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "m2_closed_v".to_owned(),
        family: closed_v_fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![],
        check_global_regular_section: true,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    let gs_closed = solve_chevalley_task(&t_closed_v)
        .chevalley()
        .cloned()
        .unwrap()
        .global_regular_section
        .unwrap();
    assert_eq!(gs_closed.exists, None);
    assert!(matches!(
        gs_closed.silence_reason,
        Some(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    // 4. M4(2) & M7: duplicate u coords on raw_sequence AND sort.rank = 2 both silence with ApplicabilityConditionNotMet
    let make_min_pres = |name: &str, rank: usize| Presentation {
        name: name.to_owned(),
        coeff_domain: CoeffDomain::Q,
        sorts: vec![SortDecl {
            name: "S".to_owned(),
            rank,
            coeff_domain: CoeffDomain::Q,
            provenance: None,
        }],
        phases: vec![PhaseDecl {
            name: "Idle".to_owned(),
            coords: vec![CoordDecl::symbolic("B", "S")],
            state_laws: vec![],
            provenance: None,
        }],
        operations: vec![OperationDecl {
            name: "nop".to_owned(),
            source_phase: "Idle".to_owned(),
            target_phase: "Idle".to_owned(),
            args: vec![],
            domain_laws: vec![],
            updates: BTreeMap::from([("B".to_owned(), PolyExpr::state("B"))]),
            provenance: None,
        }],
        observations: vec![ObservationDecl {
            name: "read".to_owned(),
            phase: "Idle".to_owned(),
            components: vec![PolyExpr::state("B")],
            provenance: None,
        }],
        provenance: Provenance::default(),
    };
    let dup_raw_fam = FamilySpec {
        name: "DupRaw".to_owned(),
        coeff_domain: CoeffDomain::Q,
        realizations: RealizationFamilySpec {
            name: "U".to_owned(),
            u_vars: vec!["u".to_owned()],
            b_vars: vec![],
            reading_q: vec![],
            space: RealizationSpace::FiniteMembers(vec![
                RealizationMember {
                    id: "u_a".to_owned(),
                    assignments: BTreeMap::from([("u".to_owned(), CoordValue::Observed(q(0)))]),
                    is_raw_candidate: false,
                    presentation: Some(make_min_pres("P1", 1)),
                    origin: src("ua", OriginKind::StaticAnalysis),
                },
                RealizationMember {
                    id: "u_b".to_owned(),
                    assignments: BTreeMap::from([("u".to_owned(), CoordValue::Observed(q(0)))]),
                    is_raw_candidate: true,
                    presentation: Some(make_min_pres("P2", 1)),
                    origin: src("ub", OriginKind::LlmCandidate),
                },
            ]),
        },
        candidates: CandidateFamilySpec {
            name: "C".to_owned(),
            c_vars: vec![],
            pi: vec![],
            space: CandidateSpace::PolynomialScheme {
                equations: vec![],
                invertibles: vec![],
                origin: src("c", OriginKind::StaticAnalysis),
            },
        },
        goodness: GoodnessSpec::Direct {
            equations: vec![],
            invertibles: vec![],
            preservation: None,
            raw_sequence: Some(RawSequenceCheck {
                start_phase: "Idle".to_owned(),
                start_state: BTreeMap::from([("B".to_owned(), q(0))]),
                steps: vec![("nop".to_owned(), vec![])],
                observation_name: "read".to_owned(),
                baseline_step_index: None,
                provenance: Provenance::default(),
            }),
        },
        reading_comparison: None,
        provenance: Provenance::default(),
    };
    let t_dup = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "dup_raw".to_owned(),
        family: dup_raw_fam.clone(),
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![],
        check_global_regular_section: false,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    assert!(matches!(
        solve_chevalley_task(&t_dup).verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    let mut r2_fam = dup_raw_fam;
    if let RealizationSpace::FiniteMembers(ref mut ms) = r2_fam.realizations.space {
        ms.pop();
        ms[0].presentation = Some(make_min_pres("P_r2", 2));
    }
    let t_r2 = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
        name: "m7_rank2".to_owned(),
        family: r2_fam,
        point_domain: PointDomain::AlgebraicClosure,
        base_value: None,
        designated_candidate: None,
        rational_fiber_probes: vec![],
        check_global_regular_section: false,
        check_universal_ring: false,
        provenance: Provenance::default(),
    })
    .unwrap();
    assert!(matches!(
        solve_chevalley_task(&t_r2).verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));
}
