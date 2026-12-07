//! AAT 第12章 §12.8–12.10 `shigure_multi_lift` 計算核単体テスト（#6839）。

use super::solve_multi_lift_task;
use crate::ir::multi_lift::{
    CheckedMultiLiftTask, MultiLiftFutureReqSpec, MultiLiftLawSpec, MultiLiftNamedVecSpec,
    MultiLiftOverlapSpec, MultiLiftTaskSpec, MultiLiftTheoryCompSpec, MultiLiftTripleSpec,
    validate_multi_lift_task,
};
use crate::ir::provenance::Provenance;
use crate::ir::result::{SilenceReason, Verdict};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::limits::{ShigureLimits, with_active_limits};
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

fn rat(n: i64) -> ScalarLit {
    ScalarLit::Q {
        num: BigInt::from(n),
        den: BigInt::from(1),
    }
}

fn fp(v: u64, p: u64) -> ScalarLit {
    ScalarLit::Fp {
        value: BigUint::from(v),
        modulus: BigUint::from(p),
    }
}

fn vec_map<const N: usize>(items: [(&str, ScalarLit); N]) -> BTreeMap<String, ScalarLit> {
    items.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()
}

fn v(s: &str) -> PolyExpr {
    PolyExpr::state(s)
}

fn mul(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Mul(Box::new(a), Box::new(b))
}

fn sub(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Sub(Box::new(a), Box::new(b))
}

fn add(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Add(Box::new(a), Box::new(b))
}

fn pow(a: PolyExpr, k: u32) -> PolyExpr {
    PolyExpr::Pow(Box::new(a), k)
}

fn ex1217_task(domain: CoeffDomain) -> CheckedMultiLiftTask {
    let dom_for_lit = domain.clone();
    let lit = |x: i64| -> ScalarLit {
        match &dom_for_lit {
            CoeffDomain::Q => rat(x),
            CoeffDomain::Fp(p) => {
                let p_i64 = i64::try_from(p.clone()).unwrap();
                let m = x.rem_euclid(p_i64) as u64;
                ScalarLit::Fp {
                    value: BigUint::from(m),
                    modulus: p.clone(),
                }
            }
            CoeffDomain::Z => ScalarLit::Z(BigInt::from(x)),
        }
    };
    validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Ex1217".to_owned(),
        coeff_domain: domain,
        provenance: Provenance::default(),
        triple_lift: Some(MultiLiftTripleSpec {
            vars: vec!["x1".into(), "x2".into(), "x3".into(), "y".into()],
            laws: vec![MultiLiftLawSpec {
                name: "cubic".into(),
                poly: sub(mul(mul(v("x1"), v("x2")), v("x3")), pow(v("y"), 2)),
            }],
            base_point: vec_map([
                ("x1", lit(0)),
                ("x2", lit(0)),
                ("x3", lit(0)),
                ("y", lit(0)),
            ]),
            directions: vec![
                MultiLiftNamedVecSpec {
                    id: "v1".into(),
                    values: vec_map([
                        ("x1", lit(-1)),
                        ("x2", lit(0)),
                        ("x3", lit(0)),
                        ("y", lit(0)),
                    ]),
                },
                MultiLiftNamedVecSpec {
                    id: "v2".into(),
                    values: vec_map([
                        ("x1", lit(0)),
                        ("x2", lit(1)),
                        ("x3", lit(0)),
                        ("y", lit(0)),
                    ]),
                },
                MultiLiftNamedVecSpec {
                    id: "v3".into(),
                    values: vec_map([
                        ("x1", lit(0)),
                        ("x2", lit(0)),
                        ("x3", lit(1)),
                        ("y", lit(0)),
                    ]),
                },
            ],
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap()
}

#[test]
fn ex1217_pairs_lift_but_triple_obstructed_over_q_f2_and_f3() {
    for dom in [
        CoeffDomain::Q,
        CoeffDomain::Fp(BigUint::from(2u32)),
        CoeffDomain::Fp(BigUint::from(3u32)),
    ] {
        let task = ex1217_task(dom.clone());
        let outcome = solve_multi_lift_task(&task);
        assert_eq!(outcome.verdict, Verdict::Refuted, "domain={dom:?}");
        let detail = outcome.multi_lift().cloned().unwrap().triple_lift.unwrap();
        assert!(detail.base_point_valid);
        assert!(detail.all_directions_tangent);
        assert_eq!(detail.pair_results.len(), 3);
        assert!(
            detail
                .pair_results
                .iter()
                .all(|p| p.mixed_obstruction_zero && p.verified)
        );
        assert_eq!(detail.triple_results.len(), 1);
        let tr = &detail.triple_results[0];
        assert!(tr.all_pairs_liftable);
        assert!(!tr.triple_lift_exists);
        assert_eq!(tr.quotient_obstruction_dim, 1);
        assert!(tr.quotient_certificate.is_some());
        assert!(tr.r3_verified);
    }
}

#[test]
fn char2_x_squared_separates_mixed_zero_from_single_param_nonzero() {
    let task = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Char2Square".to_owned(),
        coeff_domain: CoeffDomain::Fp(BigUint::from(2u32)),
        provenance: Provenance::default(),
        triple_lift: Some(MultiLiftTripleSpec {
            vars: vec!["x".into()],
            laws: vec![MultiLiftLawSpec {
                name: "sq".into(),
                poly: pow(v("x"), 2),
            }],
            base_point: vec_map([("x", fp(0, 2))]),
            directions: vec![
                MultiLiftNamedVecSpec {
                    id: "v1".into(),
                    values: vec_map([("x", fp(1, 2))]),
                },
                MultiLiftNamedVecSpec {
                    id: "v2".into(),
                    values: vec_map([("x", fp(1, 2))]),
                },
            ],
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let outcome = solve_multi_lift_task(&task);
    assert_eq!(outcome.verdict, Verdict::Established);
    let detail = outcome.multi_lift().cloned().unwrap().triple_lift.unwrap();
    assert!(detail.pair_results[0].mixed_obstruction_zero);
    assert_eq!(detail.single_param_order2.len(), 2);
    assert!(!detail.single_param_order2[0].order2_liftable);
    assert!(!detail.single_param_order2[1].order2_liftable);
}

#[test]
fn triple_lift_uses_pair_indeterminacy_uv_and_verifies_r3_residuals() {
    // f(x1, x2, x3, z) = x1*x2*x3 - x1*z, base=0:
    // v1=(1,0,0,0), v2=(0,1,0,0), v3=(0,0,1,0).
    // J = 0 => T = k^4, w_{ij} = 0 => r_w = 1 != 0 -> direct_fixed_pair_liftable = false!
    // ただし B_f(v1, t) = -t_z なので t_{23} = (0,0,0,1) \in T により U_v が r_w = 1 を打ち消し R_3 へ持ち上がる！
    let task = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "IndetLift".to_owned(),
        coeff_domain: CoeffDomain::Fp(BigUint::from(2u32)),
        provenance: Provenance::default(),
        triple_lift: Some(MultiLiftTripleSpec {
            vars: vec!["x1".into(), "x2".into(), "x3".into(), "z".into()],
            laws: vec![MultiLiftLawSpec {
                name: "f".into(),
                poly: sub(mul(mul(v("x1"), v("x2")), v("x3")), mul(v("x1"), v("z"))),
            }],
            base_point: vec_map([
                ("x1", fp(0, 2)),
                ("x2", fp(0, 2)),
                ("x3", fp(0, 2)),
                ("z", fp(0, 2)),
            ]),
            directions: vec![
                MultiLiftNamedVecSpec {
                    id: "v1".into(),
                    values: vec_map([
                        ("x1", fp(1, 2)),
                        ("x2", fp(0, 2)),
                        ("x3", fp(0, 2)),
                        ("z", fp(0, 2)),
                    ]),
                },
                MultiLiftNamedVecSpec {
                    id: "v2".into(),
                    values: vec_map([
                        ("x1", fp(0, 2)),
                        ("x2", fp(1, 2)),
                        ("x3", fp(0, 2)),
                        ("z", fp(0, 2)),
                    ]),
                },
                MultiLiftNamedVecSpec {
                    id: "v3".into(),
                    values: vec_map([
                        ("x1", fp(0, 2)),
                        ("x2", fp(0, 2)),
                        ("x3", fp(1, 2)),
                        ("z", fp(0, 2)),
                    ]),
                },
            ],
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let outcome = solve_multi_lift_task(&task);
    assert_eq!(outcome.verdict, Verdict::Established);
    let tr = &outcome
        .multi_lift()
        .cloned()
        .unwrap()
        .triple_lift
        .unwrap()
        .triple_results[0];
    assert!(!tr.direct_fixed_pair_liftable);
    assert!(tr.triple_lift_exists);
    assert_eq!(tr.indeterminacy_dim, 1);
    assert_eq!(tr.quotient_obstruction_dim, 0);
    assert!(tr.r3_verified);
}

#[test]
fn nonabelian_s3_overlap_and_abelian_cech_and_ex1219() {
    // S_3 乗法表: 0=e, 1=r, 2=r2, 3=s, 4=sr, 5=sr2
    let s3_mul = vec![
        vec![0, 1, 2, 3, 4, 5],
        vec![1, 2, 0, 5, 3, 4],
        vec![2, 0, 1, 4, 5, 3],
        vec![3, 4, 5, 0, 1, 2],
        vec![4, 5, 3, 2, 0, 1],
        vec![5, 3, 4, 1, 2, 0],
    ];
    let elems = vec!["e", "r", "r2", "s", "sr", "sr2"]
        .into_iter()
        .map(str::to_owned)
        .collect::<Vec<_>>();

    // S_3 可解例 + 例 12.19 (effective_descent = false)
    let ov_solvable = MultiLiftOverlapSpec {
        elements: elems.clone(),
        identity: 0,
        mul_table: s3_mul.clone(),
        patches: vec!["U0".into(), "U1".into(), "U2".into()],
        effective_descent: true,
        transitions: vec![
            ("U0".into(), "U1".into(), 1),
            ("U0".into(), "U2".into(), 3),
            ("U1".into(), "U2".into(), 3),
        ],
        allowed: Vec::new(),
        psis: Vec::new(),
        cocycles: Vec::new(),
    };
    let task_ok = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "S3Ok".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: Some(ov_solvable.clone()),
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let res_ok = solve_multi_lift_task(&task_ok);
    assert_eq!(res_ok.verdict, Verdict::Established);
    let d_ok = res_ok
        .multi_lift()
        .cloned()
        .unwrap()
        .nonabelian_overlap
        .unwrap();
    assert!(!d_ok.group_is_abelian);
    assert_eq!(d_ok.cocycle_values[0].value, "r");
    assert!(d_ok.compatibility_verified);
    assert!(d_ok.gluing_correction_exists);
    assert!(d_ok.solution_count > 0);
    assert!(d_ok.reevaluation.matched);

    // 許容群を恒等元 {e} に制限すると非自明 cocycle が解消できず反証される
    let mut ov_blocked = ov_solvable.clone();
    ov_blocked.allowed = vec![
        ("U0".into(), "U1".into(), vec![0]),
        ("U0".into(), "U2".into(), vec![0]),
        ("U1".into(), "U2".into(), vec![0]),
    ];
    let task_fail = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "S3Blocked".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: Some(ov_blocked),
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let res_fail = solve_multi_lift_task(&task_fail);
    assert_eq!(res_fail.verdict, Verdict::Refuted);
    let d_fail = res_fail
        .multi_lift()
        .cloned()
        .unwrap()
        .nonabelian_overlap
        .unwrap();
    assert!(!d_fail.gluing_correction_exists);

    // 例 12.19: effective_descent = false -> ApplicabilityConditionNotMet
    let mut ov_no_desc = ov_solvable;
    ov_no_desc.effective_descent = false;
    let task_nd = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Ex1219".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: Some(ov_no_desc),
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let res_nd = solve_multi_lift_task(&task_nd);
    assert!(matches!(
        res_nd.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    // 可換群 Z/3Z で Čech 加法式との一致を検証
    let z3_task = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Z3Cech".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: Some(MultiLiftOverlapSpec {
            elements: vec!["e0".into(), "g1".into(), "g2".into()],
            identity: 0,
            mul_table: vec![vec![0, 1, 2], vec![1, 2, 0], vec![2, 0, 1]],
            patches: vec!["U0".into(), "U1".into(), "U2".into()],
            effective_descent: true,
            transitions: vec![
                ("U0".into(), "U1".into(), 1),
                ("U0".into(), "U2".into(), 1),
                ("U1".into(), "U2".into(), 2),
            ],
            allowed: Vec::new(),
            psis: Vec::new(),
            cocycles: Vec::new(),
        }),
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let z3_res = solve_multi_lift_task(&z3_task);
    assert_eq!(z3_res.verdict, Verdict::Established);
    let z3_ov = z3_res
        .multi_lift()
        .cloned()
        .unwrap()
        .nonabelian_overlap
        .unwrap();
    assert!(z3_ov.group_is_abelian);
    assert_eq!(z3_ov.abelian_cech_coincides, Some(true));
}

#[test]
fn ex1222_and_prop1223_future_req_and_limits() {
    // 例 12.22: xy - t = 0 で候補 (1, 0) vs (0, 0)、要求 t = eps
    let task = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Ex1222".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: vec!["t".into()],
            internal_vars: vec!["x".into(), "y".into()],
            laws: vec![MultiLiftLawSpec {
                name: "xy_eq_t".into(),
                poly: sub(mul(v("x"), v("y")), v("t")),
            }],
            base_ring_contrast: Some("B=Z -> A=Fp has Fitt_0=A yet fails Z/p^2 lift".into()),
            candidates: vec![
                MultiLiftNamedVecSpec {
                    id: "c_smooth".into(),
                    values: vec_map([("t", rat(0)), ("x", rat(1)), ("y", rat(0))]),
                },
                MultiLiftNamedVecSpec {
                    id: "c_singular".into(),
                    values: vec_map([("t", rat(0)), ("x", rat(0)), ("y", rat(0))]),
                },
            ],
            requirements: vec![MultiLiftNamedVecSpec {
                id: "dr".into(),
                values: vec_map([("t", rat(1))]),
            }],
            theory_comparisons: Vec::new(),
        }),
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let out = solve_multi_lift_task(&task);
    assert_eq!(out.verdict, Verdict::Refuted); // c_singular fails dr!
    let fr = out.multi_lift().cloned().unwrap().future_req.unwrap();
    assert_eq!(fr.candidates.len(), 2);
    let c0 = &fr.candidates[0];
    assert!(c0.base_point_valid);
    assert_eq!(c0.coker_jz_dim, 0);
    assert!(c0.requirement_lifts[0].liftable);
    assert!(c0.requirement_lifts[0].verified);
    assert!(c0.smooth_chart_exists);
    assert!(!c0.nonzero_minors.is_empty());

    let c1 = &fr.candidates[1];
    assert!(c1.base_point_valid);
    assert_eq!(c1.coker_jz_dim, 1);
    assert!(!c1.requirement_lifts[0].liftable);
    assert!(!c1.smooth_chart_exists);

    // 命題 12.23: xy = 0 への y = 0 追加
    let p1223 = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Prop1223".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: Vec::new(),
            internal_vars: vec!["x".into(), "y".into()],
            laws: vec![MultiLiftLawSpec {
                name: "xy".into(),
                poly: mul(v("x"), v("y")),
            }],
            base_ring_contrast: None,
            candidates: vec![MultiLiftNamedVecSpec {
                id: "origin".into(),
                values: vec_map([("x", rat(0)), ("y", rat(0))]),
            }],
            requirements: Vec::new(),
            theory_comparisons: vec![MultiLiftTheoryCompSpec {
                name: "drop_y".into(),
                extra_laws: vec![MultiLiftLawSpec {
                    name: "y0".into(),
                    poly: v("y"),
                }],
            }],
        }),
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let p_out = solve_multi_lift_task(&p1223);
    assert_eq!(p_out.verdict, Verdict::Established);
    let tc = &p_out
        .multi_lift()
        .cloned()
        .unwrap()
        .future_req
        .unwrap()
        .candidates[0]
        .theory_comparisons[0];
    assert_eq!(tc.old_tangent_dim, 2);
    assert_eq!(tc.new_tangent_dim, 1);
    assert!(!tc.tangent_map_surjective);
    assert_eq!(tc.lost_tangent_directions.len(), 1);
    assert_eq!(tc.old_obstruction_dim, 1);
    assert_eq!(tc.new_obstruction_dim, 0);
    assert!(!tc.first_order_invariants_match);
    assert!(!tc.ideals_globally_equal);
    assert_eq!(tc.presentation_equivalent, Some(false));

    // P1-2 反例 (x^3=0 に x^2=0 を追加): 1次不変量は一致してもイデアル同値でないため Some(true) を出さない
    let false_pos_guard = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Prop1223FalsePosGuard".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: Vec::new(),
            internal_vars: vec!["x".into()],
            laws: vec![MultiLiftLawSpec {
                name: "x3".into(),
                poly: pow(v("x"), 3),
            }],
            base_ring_contrast: None,
            candidates: vec![MultiLiftNamedVecSpec {
                id: "origin".into(),
                values: vec_map([("x", rat(0))]),
            }],
            requirements: Vec::new(),
            theory_comparisons: vec![MultiLiftTheoryCompSpec {
                name: "add_x2".into(),
                extra_laws: vec![MultiLiftLawSpec {
                    name: "x2".into(),
                    poly: pow(v("x"), 2),
                }],
            }],
        }),
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let fp_out = solve_multi_lift_task(&false_pos_guard);
    let fp_tc = &fp_out
        .multi_lift()
        .cloned()
        .unwrap()
        .future_req
        .unwrap()
        .candidates[0]
        .theory_comparisons[0];
    assert!(fp_tc.first_order_invariants_match);
    assert!(!fp_tc.ideals_globally_equal);
    assert_eq!(fp_tc.presentation_equivalent, None);

    // 大域イデアル一致 (xy-t=0 に 2(xy-t)=0 を追加): presentation_equivalent == Some(true)
    let equal_ideal = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "Prop1223EqualIdeal".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: vec!["t".into()],
            internal_vars: vec!["x".into(), "y".into()],
            laws: vec![MultiLiftLawSpec {
                name: "nodal".into(),
                poly: sub(mul(v("x"), v("y")), v("t")),
            }],
            base_ring_contrast: None,
            candidates: vec![MultiLiftNamedVecSpec {
                id: "c_smooth".into(),
                values: vec_map([("t", rat(0)), ("x", rat(1)), ("y", rat(0))]),
            }],
            requirements: Vec::new(),
            theory_comparisons: vec![MultiLiftTheoryCompSpec {
                name: "redundant_double".into(),
                extra_laws: vec![MultiLiftLawSpec {
                    name: "nodal2".into(),
                    poly: mul(PolyExpr::int(2), sub(mul(v("x"), v("y")), v("t"))),
                }],
            }],
        }),
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let eq_out = solve_multi_lift_task(&equal_ideal);
    let eq_tc = &eq_out
        .multi_lift()
        .cloned()
        .unwrap()
        .future_req
        .unwrap()
        .candidates[0]
        .theory_comparisons[0];
    assert!(eq_tc.first_order_invariants_match);
    assert!(eq_tc.ideals_globally_equal);
    assert_eq!(eq_tc.presentation_equivalent, Some(true));

    // 上限超過 max_fitting_minors = 1 (C(2, 1) = 2 > 1 -> ResourceLimitExceeded)
    let tight = ShigureLimits {
        max_fitting_minors: 1,
        ..ShigureLimits::default()
    };
    let lim_out = with_active_limits(&tight, || solve_multi_lift_task(&task));
    assert!(matches!(
        lim_out.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
            ref limit_name,
            limit: 1,
            ..
        }) if limit_name == "max_fitting_minors"
    ));

    // domain Z -> UnsupportedCoeffRing
    let z_task = ex1217_task(CoeffDomain::Z);
    let z_out = solve_multi_lift_task(&z_task);
    assert!(matches!(
        z_out.verdict,
        Verdict::Undetermined(SilenceReason::UnsupportedCoeffRing { .. })
    ));

    // 非接方向は明示拒否 (all_directions_tangent = false -> Refuted)
    let bad_dir = validate_multi_lift_task(MultiLiftTaskSpec {
        name: "NonTan".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: Provenance::default(),
        triple_lift: Some(MultiLiftTripleSpec {
            vars: vec!["x".into(), "y".into()],
            laws: vec![MultiLiftLawSpec {
                name: "line".into(),
                poly: add(v("x"), v("y")),
            }],
            base_point: vec_map([("x", rat(0)), ("y", rat(0))]),
            directions: vec![
                MultiLiftNamedVecSpec {
                    id: "bad".into(),
                    values: vec_map([("x", rat(1)), ("y", rat(0))]),
                },
                MultiLiftNamedVecSpec {
                    id: "ok".into(),
                    values: vec_map([("x", rat(1)), ("y", rat(-1))]),
                },
            ],
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: Vec::new(),
    })
    .unwrap();
    let bad_out = solve_multi_lift_task(&bad_dir);
    assert_eq!(bad_out.verdict, Verdict::Refuted);
    let bad_tl = bad_out.multi_lift().cloned().unwrap().triple_lift.unwrap();
    assert!(!bad_tl.all_directions_tangent);
    assert_eq!(bad_tl.non_tangent_directions, vec!["bad"]);
}
