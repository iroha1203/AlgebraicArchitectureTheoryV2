//! AAT 付録 E PR レビュー指摘事項の回帰単体テスト。

use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::migration_plan::{
    CheckedMigrationPlanTask, GroupoidStateIsoSpec, GroupoidStepMorSpec, MigrationPlanTaskSpec,
    NamedBridgesSpec, TreeBagSpec, TreeCostEntrySpec, TreeCostFnSpec, TreeEdgeSpec,
    TreeGroupoidAlgoSpec, TreeGroupoidSpec, TreeRelationSpec, TreeVarSpec,
};
use archsig_shigure::ir::provenance::{OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solver::solve_migration_plan_task;
use num_bigint::BigInt;

fn prov() -> Provenance {
    Provenance::new(
        vec![SourceRef::new("app_e_reg_test", OriginKind::StaticAnalysis)],
        vec![],
    )
}

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(BigInt::from(n), BigInt::from(d)).expect("rat")
}

#[test]
fn review_regressions_empty_budget_ill_typed_groupoid_and_cost_invariance_scope() {
    // 1. 空グラフ + bridge_budget のみで min_peak_bridges=0, feasible=true
    let t_empty = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "empty_budget".into(),
        coeff_domain: CoeffDomain::Z,
        named_bridges: Some(NamedBridgesSpec {
            vertices: vec![],
            edges: vec![],
            max_width: None,
            bridge_budget: Some(1),
            fixed_stages: None,
        }),
        state_graph: None,
        tree_groupoid: None,
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_empty = solve_migration_plan_task(&t_empty);
    assert_eq!(o_empty.verdict, Verdict::Established);
    let nb_empty = o_empty
        .migration_plan()
        .cloned()
        .unwrap()
        .named_bridges
        .unwrap();
    assert_eq!(nb_empty.min_peak_bridges, Some(0));
    assert_eq!(nb_empty.feasible_within_budget, Some(true));
    assert_eq!(nb_empty.min_required_width, Some(0));

    // 2. 最適解外の同型対で費用が異なる場合も ApplicabilityConditionNotMet
    let base_vars = vec![
        TreeVarSpec {
            id: "a".into(),
            domain: vec!["idA".into(), "swA".into()],
        },
        TreeVarSpec {
            id: "e1".into(),
            domain: vec!["f_opt".into(), "f0".into(), "f1".into()],
        },
        TreeVarSpec {
            id: "b".into(),
            domain: vec!["idB".into()],
        },
    ];
    let base_rels = vec![
        TreeRelationSpec {
            id: "r0".into(),
            vars: vec!["a".into(), "e1".into()],
            tuples: vec![
                vec!["idA".into(), "f_opt".into()],
                vec!["idA".into(), "f0".into()],
                vec!["swA".into(), "f1".into()],
            ],
        },
        TreeRelationSpec {
            id: "r1".into(),
            vars: vec!["e1".into(), "b".into()],
            tuples: vec![
                vec!["f_opt".into(), "idB".into()],
                vec!["f0".into(), "idB".into()],
                vec!["f1".into(), "idB".into()],
            ],
        },
    ];
    let base_costs = vec![TreeCostFnSpec {
        id: "c1".into(),
        vars: vec!["e1".into()],
        default_cost: None,
        entries: vec![
            TreeCostEntrySpec {
                tuple: vec!["f_opt".into()],
                cost: rat(1, 1),
            },
            TreeCostEntrySpec {
                tuple: vec!["f0".into()],
                cost: rat(5, 1),
            },
            TreeCostEntrySpec {
                tuple: vec!["f1".into()],
                cost: rat(7, 1),
            },
        ],
    }];
    let grp = TreeGroupoidAlgoSpec {
        state_isos: vec![
            GroupoidStateIsoSpec {
                id: "idA".into(),
                from: "A".into(),
                to: "A".into(),
            },
            GroupoidStateIsoSpec {
                id: "swA".into(),
                from: "A".into(),
                to: "A".into(),
            },
            GroupoidStateIsoSpec {
                id: "idB".into(),
                from: "B".into(),
                to: "B".into(),
            },
        ],
        state_identities: vec![("A".into(), "idA".into()), ("B".into(), "idB".into())],
        state_compositions: vec![
            ("idA".into(), "idA".into(), "idA".into()),
            ("idA".into(), "swA".into(), "swA".into()),
            ("swA".into(), "idA".into(), "swA".into()),
            ("swA".into(), "swA".into(), "idA".into()),
            ("idB".into(), "idB".into(), "idB".into()),
        ],
        state_var: None,
        alpha_var: Some("a".into()),
        beta_var: Some("b".into()),
        step_vars: vec!["e1".into()],
        conn_vars: vec![],
        fixed_vars: vec![],
        step_mors: vec![
            GroupoidStepMorSpec {
                id: "mf_opt".into(),
                from: "f_opt".into(),
                to: "f_opt".into(),
                src_iso: "idA".into(),
                dst_iso: "idB".into(),
            },
            GroupoidStepMorSpec {
                id: "mf0".into(),
                from: "f0".into(),
                to: "f0".into(),
                src_iso: "idA".into(),
                dst_iso: "idB".into(),
            },
            GroupoidStepMorSpec {
                id: "mf1".into(),
                from: "f1".into(),
                to: "f1".into(),
                src_iso: "idA".into(),
                dst_iso: "idB".into(),
            },
            GroupoidStepMorSpec {
                id: "m01".into(),
                from: "f0".into(),
                to: "f1".into(),
                src_iso: "swA".into(),
                dst_iso: "idB".into(),
            },
            GroupoidStepMorSpec {
                id: "m10".into(),
                from: "f1".into(),
                to: "f0".into(),
                src_iso: "swA".into(),
                dst_iso: "idB".into(),
            },
        ],
        step_identities: vec![
            ("f_opt".into(), "mf_opt".into()),
            ("f0".into(), "mf0".into()),
            ("f1".into(), "mf1".into()),
        ],
        step_compositions: vec![
            ("mf_opt".into(), "mf_opt".into(), "mf_opt".into()),
            ("mf0".into(), "mf0".into(), "mf0".into()),
            ("mf0".into(), "m10".into(), "m10".into()),
            ("m01".into(), "mf0".into(), "m01".into()),
            ("m10".into(), "m01".into(), "mf0".into()),
            ("mf1".into(), "mf1".into(), "mf1".into()),
            ("mf1".into(), "m01".into(), "m01".into()),
            ("m10".into(), "mf1".into(), "m10".into()),
            ("m01".into(), "m10".into(), "mf1".into()),
        ],
    };
    let make_tg_task = |name: &str, mut tg_spec: TreeGroupoidSpec| {
        tg_spec.bags = vec![
            TreeBagSpec {
                id: "b0".into(),
                vars: vec!["a".into(), "e1".into()],
            },
            TreeBagSpec {
                id: "b1".into(),
                vars: vec!["e1".into(), "b".into()],
            },
        ];
        tg_spec.tree_edges = vec![TreeEdgeSpec {
            a: "b0".into(),
            b: "b1".into(),
        }];
        CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
            name: name.into(),
            coeff_domain: CoeffDomain::Q,
            named_bridges: None,
            state_graph: None,
            tree_groupoid: Some(tg_spec),
            unbounded_paths: false,
            infinite_candidates: false,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap()
    };
    let tg_nonopt = TreeGroupoidSpec {
        steps: 1,
        vars: base_vars.clone(),
        relations: base_rels.clone(),
        cost_fns: base_costs.clone(),
        bags: vec![],
        tree_edges: vec![],
        groupoid: Some(grp.clone()),
    };
    let out_nonopt = solve_migration_plan_task(&make_tg_task("nonopt_diff", tg_nonopt));
    assert!(matches!(
        out_nonopt.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    // 3. 不正型 state_compose と最適対象値の step_identity 欠落 -> ApplicabilityConditionNotMet
    let mut grp_ill = grp.clone();
    grp_ill
        .state_compositions
        .push(("swA".into(), "idB".into(), "idA".into()));
    let mut costs_ok = base_costs;
    costs_ok[0].entries[2].cost = rat(5, 1);
    let tg_ill = TreeGroupoidSpec {
        steps: 1,
        vars: base_vars.clone(),
        relations: base_rels.clone(),
        cost_fns: costs_ok.clone(),
        bags: vec![],
        tree_edges: vec![],
        groupoid: Some(grp_ill),
    };
    assert!(matches!(
        solve_migration_plan_task(&make_tg_task("ill_comp", tg_ill)).verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    let mut grp_missing_opt_id = grp.clone();
    grp_missing_opt_id.step_mors.retain(|m| m.from != "f_opt");
    grp_missing_opt_id
        .step_identities
        .retain(|(o, _)| o != "f_opt");
    grp_missing_opt_id
        .step_compositions
        .retain(|(l, _, _)| l != "mf_opt");
    let tg_missing_id = TreeGroupoidSpec {
        steps: 1,
        vars: base_vars,
        relations: base_rels,
        cost_fns: costs_ok,
        bags: vec![],
        tree_edges: vec![],
        groupoid: Some(grp_missing_opt_id),
    };
    assert!(matches!(
        solve_migration_plan_task(&make_tg_task("missing_opt_step_id", tg_missing_id)).verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    // 4. total_space > 256 のときは cost_invariance_verified == None
    let mut big_vars = vec![
        TreeVarSpec {
            id: "a".into(),
            domain: vec!["idA".into(), "swA".into()],
        },
        TreeVarSpec {
            id: "e1".into(),
            domain: vec!["f0".into(), "f1".into()],
        },
        TreeVarSpec {
            id: "b".into(),
            domain: vec!["idB".into()],
        },
    ];
    let mut big_bags = vec![
        TreeBagSpec {
            id: "b0".into(),
            vars: vec!["a".into(), "e1".into()],
        },
        TreeBagSpec {
            id: "b1".into(),
            vars: vec!["e1".into(), "b".into()],
        },
    ];
    let mut big_edges = vec![TreeEdgeSpec {
        a: "b0".into(),
        b: "b1".into(),
    }];
    let mut big_grp = grp;
    for k in 0..4 {
        let vid = format!("big{k}");
        let bid = format!("bb{k}");
        big_grp.fixed_vars.push(vid.clone());
        big_vars.push(TreeVarSpec {
            id: vid.clone(),
            domain: vec!["0".into(), "1".into(), "2".into(), "3".into()],
        });
        big_bags.push(TreeBagSpec {
            id: bid.clone(),
            vars: vec![vid],
        });
        big_edges.push(TreeEdgeSpec {
            a: "b0".into(),
            b: bid,
        });
    }
    let tg_big = TreeGroupoidSpec {
        steps: 1,
        vars: big_vars,
        relations: vec![
            TreeRelationSpec {
                id: "r0".into(),
                vars: vec!["a".into(), "e1".into()],
                tuples: vec![
                    vec!["idA".into(), "f0".into()],
                    vec!["swA".into(), "f1".into()],
                ],
            },
            TreeRelationSpec {
                id: "r1".into(),
                vars: vec!["e1".into(), "b".into()],
                tuples: vec![
                    vec!["f0".into(), "idB".into()],
                    vec!["f1".into(), "idB".into()],
                ],
            },
        ],
        cost_fns: vec![TreeCostFnSpec {
            id: "c1".into(),
            vars: vec!["e1".into()],
            default_cost: Some(rat(5, 1)),
            entries: vec![],
        }],
        bags: big_bags,
        tree_edges: big_edges,
        groupoid: Some(big_grp),
    };
    let t_big = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "big_space_none".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(tg_big),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_big = solve_migration_plan_task(&t_big);
    assert_eq!(o_big.verdict, Verdict::Established);
    let gr_big = o_big
        .migration_plan()
        .cloned()
        .unwrap()
        .tree_groupoid
        .unwrap()
        .groupoid
        .unwrap();
    assert_eq!(gr_big.cost_invariance_verified, None);
}

#[test]
fn round2_undefined_conn_composition_rejected_and_long_chain_no_blowup() {
    // 1. P1: steps=2 で lam が別状態 U 上にあり state_comp_map が両方 None でも受容されないこと
    let tg_bad_lam = TreeGroupoidSpec {
        steps: 2,
        vars: vec![
            TreeVarSpec {
                id: "a".into(),
                domain: vec!["idA".into()],
            },
            TreeVarSpec {
                id: "e1".into(),
                domain: vec!["f0".into()],
            },
            TreeVarSpec {
                id: "lam".into(),
                domain: vec!["idU".into()],
            },
            TreeVarSpec {
                id: "e2".into(),
                domain: vec!["g0".into()],
            },
            TreeVarSpec {
                id: "b".into(),
                domain: vec!["idB".into()],
            },
        ],
        relations: vec![],
        cost_fns: vec![TreeCostFnSpec {
            id: "c0".into(),
            vars: vec!["e1".into()],
            default_cost: Some(rat(1, 1)),
            entries: vec![],
        }],
        bags: vec![TreeBagSpec {
            id: "b0".into(),
            vars: vec![
                "a".into(),
                "e1".into(),
                "lam".into(),
                "e2".into(),
                "b".into(),
            ],
        }],
        tree_edges: vec![],
        groupoid: Some(TreeGroupoidAlgoSpec {
            state_isos: vec![
                GroupoidStateIsoSpec {
                    id: "idA".into(),
                    from: "A".into(),
                    to: "A".into(),
                },
                GroupoidStateIsoSpec {
                    id: "idM".into(),
                    from: "M".into(),
                    to: "M".into(),
                },
                GroupoidStateIsoSpec {
                    id: "idB".into(),
                    from: "B".into(),
                    to: "B".into(),
                },
                GroupoidStateIsoSpec {
                    id: "idU".into(),
                    from: "U".into(),
                    to: "U".into(),
                },
            ],
            state_identities: vec![
                ("A".into(), "idA".into()),
                ("M".into(), "idM".into()),
                ("B".into(), "idB".into()),
                ("U".into(), "idU".into()),
            ],
            state_compositions: vec![
                ("idA".into(), "idA".into(), "idA".into()),
                ("idM".into(), "idM".into(), "idM".into()),
                ("idB".into(), "idB".into(), "idB".into()),
                ("idU".into(), "idU".into(), "idU".into()),
            ],
            state_var: None,
            alpha_var: Some("a".into()),
            beta_var: Some("b".into()),
            step_vars: vec!["e1".into(), "e2".into()],
            conn_vars: vec!["lam".into()],
            fixed_vars: vec![],
            step_mors: vec![
                GroupoidStepMorSpec {
                    id: "mf".into(),
                    from: "f0".into(),
                    to: "f0".into(),
                    src_iso: "idA".into(),
                    dst_iso: "idM".into(),
                },
                GroupoidStepMorSpec {
                    id: "mg".into(),
                    from: "g0".into(),
                    to: "g0".into(),
                    src_iso: "idM".into(),
                    dst_iso: "idB".into(),
                },
            ],
            step_identities: vec![("f0".into(), "mf".into()), ("g0".into(), "mg".into())],
            step_compositions: vec![
                ("mf".into(), "mf".into(), "mf".into()),
                ("mg".into(), "mg".into(), "mg".into()),
            ],
        }),
    };
    let t_bad = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "bad_lam_endpoint".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(tg_bad_lam),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_bad = solve_migration_plan_task(&t_bad);
    let gr_bad = o_bad
        .migration_plan()
        .cloned()
        .unwrap()
        .tree_groupoid
        .unwrap()
        .groupoid
        .unwrap();
    assert_eq!(gr_bad.morphism_count, 0);
    assert!(!gr_bad.groupoid_verified);

    // 2. P2: steps=25 (total_space=1 <= 256) with 2 automorphisms/step completes cleanly via HashSet frontier
    let mut long_vars = vec![TreeVarSpec {
        id: "a".into(),
        domain: vec!["idS".into()],
    }];
    let mut long_steps = Vec::new();
    let mut long_conns = Vec::new();
    let mut all_names = vec!["a".to_owned()];
    for k in 0..25 {
        let sv = format!("e{k}");
        long_vars.push(TreeVarSpec {
            id: sv.clone(),
            domain: vec!["f".into()],
        });
        long_steps.push(sv.clone());
        all_names.push(sv);
        if k + 1 < 25 {
            let cv = format!("c{k}");
            long_vars.push(TreeVarSpec {
                id: cv.clone(),
                domain: vec!["idS".into()],
            });
            long_conns.push(cv.clone());
            all_names.push(cv);
        }
    }
    long_vars.push(TreeVarSpec {
        id: "b".into(),
        domain: vec!["idS".into()],
    });
    all_names.push("b".into());
    let t_long = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "long_chain_25".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(TreeGroupoidSpec {
            steps: 25,
            vars: long_vars,
            relations: vec![],
            cost_fns: vec![],
            bags: vec![TreeBagSpec {
                id: "b0".into(),
                vars: all_names,
            }],
            tree_edges: vec![],
            groupoid: Some(TreeGroupoidAlgoSpec {
                state_isos: vec![
                    GroupoidStateIsoSpec {
                        id: "idS".into(),
                        from: "S".into(),
                        to: "S".into(),
                    },
                    GroupoidStateIsoSpec {
                        id: "swS".into(),
                        from: "S".into(),
                        to: "S".into(),
                    },
                ],
                state_identities: vec![("S".into(), "idS".into())],
                state_compositions: vec![
                    ("idS".into(), "idS".into(), "idS".into()),
                    ("idS".into(), "swS".into(), "swS".into()),
                    ("swS".into(), "idS".into(), "swS".into()),
                    ("swS".into(), "swS".into(), "idS".into()),
                ],
                state_var: None,
                alpha_var: Some("a".into()),
                beta_var: Some("b".into()),
                step_vars: long_steps,
                conn_vars: long_conns,
                fixed_vars: vec![],
                step_mors: vec![
                    GroupoidStepMorSpec {
                        id: "idf".into(),
                        from: "f".into(),
                        to: "f".into(),
                        src_iso: "idS".into(),
                        dst_iso: "idS".into(),
                    },
                    GroupoidStepMorSpec {
                        id: "swf".into(),
                        from: "f".into(),
                        to: "f".into(),
                        src_iso: "swS".into(),
                        dst_iso: "swS".into(),
                    },
                ],
                step_identities: vec![("f".into(), "idf".into())],
                step_compositions: vec![
                    ("idf".into(), "idf".into(), "idf".into()),
                    ("idf".into(), "swf".into(), "swf".into()),
                    ("swf".into(), "idf".into(), "swf".into()),
                    ("swf".into(), "swf".into(), "idf".into()),
                ],
            }),
        }),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_long = solve_migration_plan_task(&t_long);
    assert_eq!(out_long.verdict, Verdict::Established);
    let gr_long = out_long
        .migration_plan()
        .cloned()
        .unwrap()
        .tree_groupoid
        .unwrap()
        .groupoid
        .unwrap();
    assert_eq!(gr_long.cost_invariance_verified, Some(true));
}
