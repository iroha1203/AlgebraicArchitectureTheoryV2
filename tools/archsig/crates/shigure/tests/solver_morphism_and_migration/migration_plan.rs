//! AAT 付録 E（§E.1–E.5）`shigure_migration_plan` ソルバ網羅単体テスト（総当たり相互検算含む）。

use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::migration_plan::{
    CheckedMigrationPlanTask, GroupoidStateIsoSpec, GroupoidStepMorSpec, MigrationPlanTaskSpec,
    NamedBridgeEdgeSpec, NamedBridgesSpec, StateGraphEdgeSpec, StateGraphSpec, StateGraphStateSpec,
    TreeBagSpec, TreeCostEntrySpec, TreeCostFnSpec, TreeEdgeSpec, TreeGroupoidAlgoSpec,
    TreeGroupoidSpec, TreeRelationSpec, TreeVarSpec,
};
use archsig_shigure::ir::provenance::{OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::limits::{ShigureLimits, with_active_limits};
use archsig_shigure::solver::solve_migration_plan_task;
use num_bigint::BigInt;
use std::collections::{BTreeSet, HashMap, VecDeque};

fn prov() -> Provenance {
    Provenance::new(
        vec![SourceRef::new("app_e_test", OriginKind::StaticAnalysis)],
        vec![],
    )
}

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(BigInt::from(n), BigInt::from(d)).expect("rat")
}

/// 独立総当たりによる順序付き分割 (1 <= |B_i| <= w) の最小ピーク切断サイズ検算
fn brute_force_bridge_peak(n: usize, edges: &[(usize, usize)], w: usize) -> u64 {
    if n == 0 {
        return 0;
    }
    fn rec(
        rem: usize,
        mask: usize,
        edges: &[(usize, usize)],
        w: usize,
        memo: &mut HashMap<usize, u64>,
    ) -> u64 {
        if rem == 0 {
            return 0;
        }
        if let Some(&v) = memo.get(&mask) {
            return v;
        }
        let mut best = u64::MAX;
        // rem の非空部分集合 sub (size <= w)
        let mut sub = rem;
        while sub > 0 {
            if (sub.count_ones() as usize) <= w {
                let next_mask = mask | sub;
                let cut = edges
                    .iter()
                    .filter(|&&(u, v)| {
                        let su = (next_mask & (1 << u)) != 0;
                        let sv = (next_mask & (1 << v)) != 0;
                        su != sv
                    })
                    .count() as u64;
                let sub_peak = cut.max(rec(rem ^ sub, next_mask, edges, w, memo));
                best = best.min(sub_peak);
            }
            sub = (sub - 1) & rem;
        }
        memo.insert(mask, best);
        best
    }
    let all = (1usize << n) - 1;
    rec(all, 0, edges, w, &mut HashMap::new())
}

type GraphCase<'a> = (&'a str, usize, Vec<(usize, usize)>);

#[test]
fn named_bridges_matches_brute_force_and_budget_rules() {
    let graphs: Vec<GraphCase<'_>> = vec![
        ("empty", 0, vec![]),
        ("path_p5", 5, vec![(0, 1), (1, 2), (2, 3), (3, 4)]),
        ("cycle_c5", 5, vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        ("star_k1_4", 5, vec![(0, 1), (0, 2), (0, 3), (0, 4)]),
        ("disconn_2p2", 4, vec![(0, 1), (2, 3)]),
    ];
    for (name, n, edge_pairs) in &graphs {
        let vertices: Vec<String> = (0..*n).map(|i| format!("v{i}")).collect();
        let edges: Vec<NamedBridgeEdgeSpec> = edge_pairs
            .iter()
            .enumerate()
            .map(|(i, &(u, v))| NamedBridgeEdgeSpec {
                id: format!("e{i}"),
                u: format!("v{u}"),
                v: format!("v{v}"),
            })
            .collect();
        for w in 1..=(*n).max(1) {
            let expected = brute_force_bridge_peak(*n, edge_pairs, w);
            let task = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
                name: format!("{name}_w{w}"),
                coeff_domain: CoeffDomain::Z,
                named_bridges: Some(NamedBridgesSpec {
                    vertices: vertices.clone(),
                    edges: edges.clone(),
                    max_width: Some(w as u64),
                    bridge_budget: None,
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
            let out = solve_migration_plan_task(&task);
            assert_eq!(out.verdict, Verdict::Established);
            let res = out
                .migration_plan()
                .cloned()
                .unwrap()
                .named_bridges
                .unwrap();
            assert_eq!(
                res.min_peak_bridges,
                Some(expected),
                "failed for {name} w={w}"
            );
            assert!(res.reeval_verified);
        }
    }

    // 接続予算 0 で |V|=4 > w=2 の連結グラフは移行不能（Refuted + EmptyWitness）
    let p4_edges: Vec<NamedBridgeEdgeSpec> = [(0, 1), (1, 2), (2, 3)]
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| NamedBridgeEdgeSpec {
            id: format!("e{i}"),
            u: format!("v{u}"),
            v: format!("v{v}"),
        })
        .collect();
    let impossible = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "zero_budget_impossible".to_owned(),
        coeff_domain: CoeffDomain::Z,
        named_bridges: Some(NamedBridgesSpec {
            vertices: vec!["v0".into(), "v1".into(), "v2".into(), "v3".into()],
            edges: p4_edges.clone(),
            max_width: Some(2),
            bridge_budget: Some(0),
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
    let out_imp = solve_migration_plan_task(&impossible);
    assert_eq!(out_imp.verdict, Verdict::Refuted);
    assert!(out_imp.empty_witness.is_some());
    let imp_res = out_imp
        .migration_plan()
        .cloned()
        .unwrap()
        .named_bridges
        .unwrap();
    assert_eq!(imp_res.feasible_within_budget, Some(false));
    assert_eq!(imp_res.min_required_width, Some(4));

    // 命題 E.7: 固定順の包含最小接続列 \partial_G M_i
    let star_edges: Vec<NamedBridgeEdgeSpec> = [(0, 1), (0, 2), (0, 3)]
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| NamedBridgeEdgeSpec {
            id: format!("e{i}"),
            u: format!("v{u}"),
            v: format!("v{v}"),
        })
        .collect();
    let prop_e7 = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "prop_e7_fixed".to_owned(),
        coeff_domain: CoeffDomain::Z,
        named_bridges: Some(NamedBridgesSpec {
            vertices: vec!["v0".into(), "v1".into(), "v2".into(), "v3".into()],
            edges: star_edges,
            max_width: None,
            bridge_budget: Some(1),
            fixed_stages: Some(vec![
                vec!["v1".into()],
                vec!["v2".into()],
                vec!["v3".into()],
                vec!["v0".into()],
            ]),
        }),
        state_graph: None,
        tree_groupoid: None,
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_e7 = solve_migration_plan_task(&prop_e7);
    assert_eq!(out_e7.verdict, Verdict::Established);
    let res_e7 = out_e7
        .migration_plan()
        .cloned()
        .unwrap()
        .named_bridges
        .unwrap();
    assert_eq!(res_e7.fixed_stages_peak, Some(3));
    assert_eq!(res_e7.min_required_width, Some(2));
    assert_eq!(res_e7.min_peak_bridges, Some(1));
}

#[test]
fn state_graph_optimality_and_zero_cost_cycle_word_enumeration() {
    // 資源と費用のトレードオフ + 多重辺 + 零費用閉路（s1 -> s2 -> s1 費用 0）
    let edges = vec![
        StateGraphEdgeSpec {
            id: "e_high_res".into(),
            from: "s0".into(),
            to: "s3".into(),
            cost: rat(1, 10),
            width: 1,
        },
        StateGraphEdgeSpec {
            id: "e_too_wide".into(),
            from: "s0".into(),
            to: "s3".into(),
            cost: rat(0, 1),
            width: 5,
        },
        StateGraphEdgeSpec {
            id: "e01_a".into(),
            from: "s0".into(),
            to: "s1".into(),
            cost: rat(1, 2),
            width: 2,
        },
        StateGraphEdgeSpec {
            id: "e01_b".into(),
            from: "s0".into(),
            to: "s1".into(),
            cost: rat(3, 2),
            width: 1,
        },
        StateGraphEdgeSpec {
            id: "z12".into(),
            from: "s1".into(),
            to: "s2".into(),
            cost: rat(0, 1),
            width: 1,
        },
        StateGraphEdgeSpec {
            id: "z21".into(),
            from: "s2".into(),
            to: "s1".into(),
            cost: rat(0, 1),
            width: 1,
        },
        StateGraphEdgeSpec {
            id: "e23".into(),
            from: "s2".into(),
            to: "s3".into(),
            cost: rat(3, 4),
            width: 2,
        },
    ];
    let spec = StateGraphSpec {
        states: vec![
            StateGraphStateSpec {
                id: "s0".into(),
                resource: 1,
            },
            StateGraphStateSpec {
                id: "s1".into(),
                resource: 2,
            },
            StateGraphStateSpec {
                id: "s2".into(),
                resource: 2,
            },
            StateGraphStateSpec {
                id: "s3".into(),
                resource: 1,
            },
        ],
        edges: edges.clone(),
        start: "s0".into(),
        goal: "s3".into(),
        max_width: 2,
    };
    // 幅 2 で s0->s3 は e_high_res があるので resource=1 で直接 1/10 の方が小さく到達可能！
    // e_high_res の状態を s_mid (resource=10) に移して試す：
    let mut sg_tradeoff = spec.clone();
    sg_tradeoff.states.push(StateGraphStateSpec {
        id: "s_hi".into(),
        resource: 10,
    });
    sg_tradeoff.edges[0].to = "s_hi".into();
    sg_tradeoff.edges.push(StateGraphEdgeSpec {
        id: "e_hi_3".into(),
        from: "s_hi".into(),
        to: "s3".into(),
        cost: rat(1, 10),
        width: 1,
    });
    let task = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "thm_e5_cycle".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: Some(sg_tradeoff.clone()),
        tree_groupoid: None,
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out = solve_migration_plan_task(&task);
    assert_eq!(out.verdict, Verdict::Established);
    let sg = out.migration_plan().cloned().unwrap().state_graph.unwrap();
    assert!(sg.reachable);
    // 最小ピーク資源 = 2（s_hi を通る低費用経路よりも資源優先の \rho_* = 2）
    assert_eq!(sg.min_peak_resource, Some(2));
    assert_eq!(sg.min_total_cost.as_deref(), Some("5/4"));
    assert!(sg.reeval_verified);
    let owg = sg.optimal_word_graph.unwrap();
    assert!(owg.has_zero_cost_cycles);
    assert_eq!(owg.zero_cost_cycle_edges, vec!["z12", "z21"]);

    // 独立有界長語列挙 (len <= 6) で G_opt の語集合と完全一致することを確認
    let enumerate_words =
        |use_edges: &[StateGraphEdgeSpec], rho_cap: u64| -> BTreeSet<Vec<String>> {
            let res_map: HashMap<&str, u64> = sg_tradeoff
                .states
                .iter()
                .map(|s| (s.id.as_str(), s.resource))
                .collect();
            let mut q: VecDeque<(&str, Vec<String>, Rat)> = VecDeque::new();
            q.push_back(("s0", vec![], rat(0, 1)));
            let mut out_words = BTreeSet::new();
            while let Some((cur, word, cost)) = q.pop_front() {
                if cur == "s3" && cost == rat(5, 4) {
                    out_words.insert(word.clone());
                }
                if word.len() == 7 {
                    continue;
                }
                for e in use_edges {
                    if e.from == cur && e.width <= 2 && res_map[e.to.as_str()] <= rho_cap {
                        let mut nw = word.clone();
                        nw.push(e.id.clone());
                        q.push_back((e.to.as_str(), nw, &cost + &e.cost));
                    }
                }
            }
            out_words
        };
    let expected_opt_words = enumerate_words(&sg_tradeoff.edges, 2);
    let opt_edge_specs: Vec<StateGraphEdgeSpec> = owg
        .edges
        .iter()
        .map(|oe| StateGraphEdgeSpec {
            id: oe.edge_id.clone(),
            from: oe.from.clone(),
            to: oe.to.clone(),
            cost: sg_tradeoff
                .edges
                .iter()
                .find(|x| x.id == oe.edge_id)
                .unwrap()
                .cost
                .clone(),
            width: oe.width,
        })
        .collect();
    let generated_by_opt_graph = enumerate_words(&opt_edge_specs, u64::MAX);
    assert_eq!(generated_by_opt_graph, expected_opt_words);
    assert!(expected_opt_words.len() >= 3); // (e01_a, z12, e23), (e01_a, z12, z21, z12, e23), ...

    // start == goal 長さ 0 & 到達不能ケース
    let mut unreach = sg_tradeoff;
    unreach.max_width = 0;
    let t_unreach = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "unreach".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: Some(unreach),
        tree_groupoid: None,
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_unreach = solve_migration_plan_task(&t_unreach);
    assert_eq!(o_unreach.verdict, Verdict::Refuted);
    assert!(
        !o_unreach
            .migration_plan()
            .cloned()
            .unwrap()
            .state_graph
            .unwrap()
            .reachable
    );
}

#[test]
fn tree_groupoid_two_point_automorphism_empty_and_invariance_checks() {
    // n=2 段の連鎖 + 2 点自己同型 {id, swap} を含む全 groupoid 回復と小空間不変性検査
    let tg = TreeGroupoidSpec {
        steps: 2,
        vars: vec![
            TreeVarSpec {
                id: "a".into(),
                domain: vec!["idA".into(), "swA".into()],
            },
            TreeVarSpec {
                id: "e1".into(),
                domain: vec!["f0".into(), "f1".into()],
            },
            TreeVarSpec {
                id: "lam".into(),
                domain: vec!["idM".into(), "swM".into()],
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
        relations: vec![
            TreeRelationSpec {
                id: "compat_start".into(),
                vars: vec!["a".into(), "e1".into()],
                tuples: vec![
                    vec!["idA".into(), "f0".into()],
                    vec!["swA".into(), "f1".into()],
                ],
            },
            TreeRelationSpec {
                id: "compat_mid".into(),
                vars: vec!["e1".into(), "lam".into(), "e2".into()],
                tuples: vec![
                    vec!["f0".into(), "idM".into(), "g0".into()],
                    vec!["f1".into(), "swM".into(), "g0".into()],
                ],
            },
            TreeRelationSpec {
                id: "compat_end".into(),
                vars: vec!["e2".into(), "b".into()],
                tuples: vec![vec!["g0".into(), "idB".into()]],
            },
        ],
        cost_fns: vec![
            TreeCostFnSpec {
                id: "step1_cost".into(),
                vars: vec!["e1".into()],
                default_cost: None,
                entries: vec![
                    TreeCostEntrySpec {
                        tuple: vec!["f0".into()],
                        cost: rat(1, 3),
                    },
                    TreeCostEntrySpec {
                        tuple: vec!["f1".into()],
                        cost: rat(1, 3),
                    },
                ],
            },
            TreeCostFnSpec {
                id: "step2_cost".into(),
                vars: vec!["e2".into()],
                default_cost: Some(rat(2, 3)),
                entries: vec![],
            },
        ],
        bags: vec![
            TreeBagSpec {
                id: "b0".into(),
                vars: vec!["a".into(), "e1".into()],
            },
            TreeBagSpec {
                id: "b1".into(),
                vars: vec!["e1".into(), "lam".into(), "e2".into()],
            },
            TreeBagSpec {
                id: "b2".into(),
                vars: vec!["e2".into(), "b".into()],
            },
        ],
        tree_edges: vec![
            TreeEdgeSpec {
                a: "b0".into(),
                b: "b1".into(),
            },
            TreeEdgeSpec {
                a: "b1".into(),
                b: "b2".into(),
            },
        ],
        groupoid: Some(TreeGroupoidAlgoSpec {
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
                    id: "idM".into(),
                    from: "M".into(),
                    to: "M".into(),
                },
                GroupoidStateIsoSpec {
                    id: "swM".into(),
                    from: "M".into(),
                    to: "M".into(),
                },
                GroupoidStateIsoSpec {
                    id: "idB".into(),
                    from: "B".into(),
                    to: "B".into(),
                },
            ],
            state_identities: vec![
                ("A".into(), "idA".into()),
                ("M".into(), "idM".into()),
                ("B".into(), "idB".into()),
            ],
            state_compositions: vec![
                ("idA".into(), "idA".into(), "idA".into()),
                ("idA".into(), "swA".into(), "swA".into()),
                ("swA".into(), "idA".into(), "swA".into()),
                ("swA".into(), "swA".into(), "idA".into()),
                ("idM".into(), "idM".into(), "idM".into()),
                ("idM".into(), "swM".into(), "swM".into()),
                ("swM".into(), "idM".into(), "swM".into()),
                ("swM".into(), "swM".into(), "idM".into()),
                ("idB".into(), "idB".into(), "idB".into()),
            ],
            state_var: None,
            alpha_var: Some("a".into()),
            beta_var: Some("b".into()),
            step_vars: vec!["e1".into(), "e2".into()],
            conn_vars: vec!["lam".into()],
            fixed_vars: vec![],
            step_mors: vec![
                GroupoidStepMorSpec {
                    id: "m_f0".into(),
                    from: "f0".into(),
                    to: "f0".into(),
                    src_iso: "idA".into(),
                    dst_iso: "idM".into(),
                },
                GroupoidStepMorSpec {
                    id: "m_f1".into(),
                    from: "f1".into(),
                    to: "f1".into(),
                    src_iso: "idA".into(),
                    dst_iso: "idM".into(),
                },
                GroupoidStepMorSpec {
                    id: "m_f01".into(),
                    from: "f0".into(),
                    to: "f1".into(),
                    src_iso: "swA".into(),
                    dst_iso: "swM".into(),
                },
                GroupoidStepMorSpec {
                    id: "m_f10".into(),
                    from: "f1".into(),
                    to: "f0".into(),
                    src_iso: "swA".into(),
                    dst_iso: "swM".into(),
                },
                GroupoidStepMorSpec {
                    id: "m_g0".into(),
                    from: "g0".into(),
                    to: "g0".into(),
                    src_iso: "idM".into(),
                    dst_iso: "idB".into(),
                },
                GroupoidStepMorSpec {
                    id: "m_g0_sw".into(),
                    from: "g0".into(),
                    to: "g0".into(),
                    src_iso: "swM".into(),
                    dst_iso: "idB".into(),
                },
            ],
            step_identities: vec![
                ("f0".into(), "m_f0".into()),
                ("f1".into(), "m_f1".into()),
                ("g0".into(), "m_g0".into()),
            ],
            step_compositions: vec![
                ("m_f0".into(), "m_f0".into(), "m_f0".into()),
                ("m_f0".into(), "m_f10".into(), "m_f10".into()),
                ("m_f01".into(), "m_f0".into(), "m_f01".into()),
                ("m_f10".into(), "m_f01".into(), "m_f0".into()),
                ("m_f1".into(), "m_f1".into(), "m_f1".into()),
                ("m_f1".into(), "m_f01".into(), "m_f01".into()),
                ("m_f10".into(), "m_f1".into(), "m_f10".into()),
                ("m_f01".into(), "m_f10".into(), "m_f1".into()),
                ("m_g0".into(), "m_g0".into(), "m_g0".into()),
                ("m_g0".into(), "m_g0_sw".into(), "m_g0_sw".into()),
                ("m_g0_sw".into(), "m_g0".into(), "m_g0_sw".into()),
                ("m_g0_sw".into(), "m_g0_sw".into(), "m_g0".into()),
            ],
        }),
    };

    let task = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "thm_e6_two_point".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(tg.clone()),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out = solve_migration_plan_task(&task);
    assert_eq!(out.verdict, Verdict::Established);
    let res = out
        .migration_plan()
        .cloned()
        .unwrap()
        .tree_groupoid
        .unwrap();
    assert_eq!(res.min_total_cost.as_deref(), Some("1"));
    assert_eq!(res.optimal_objects.len(), 2);
    let gr = res.groupoid.unwrap();
    assert_eq!(gr.isomorphism_class_count, 1);
    assert_eq!(gr.object_count, 2);
    assert_eq!(gr.morphism_count, 4); // (f0->f0, f0->f1, f1->f0, f1->f1)
    assert!(gr.groupoid_verified);
    assert_eq!(gr.cost_invariance_verified, Some(true));

    // 費用比較非不変の検出: f1 側だけ費用を増やすと両者は同型なのに費用が異なる
    let mut bad_cost = tg.clone();
    bad_cost.cost_fns[0].entries[1].cost = rat(5, 3);
    let t_bad = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "bad_inv".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(bad_cost),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_bad = solve_migration_plan_task(&t_bad);
    assert!(matches!(
        o_bad.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    // 空族 -> Refuted + empty_family = true
    let mut empty_tg = tg;
    empty_tg.relations[0].tuples.clear();
    let t_emp = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
        name: "empty_tg".into(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(empty_tg),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let o_emp = solve_migration_plan_task(&t_emp);
    assert_eq!(o_emp.verdict, Verdict::Refuted);
    assert!(o_emp.empty_witness.is_some());
    assert!(
        o_emp
            .migration_plan()
            .cloned()
            .unwrap()
            .tree_groupoid
            .unwrap()
            .empty_family
    );
}

#[test]
fn shigure_limits_trigger_resource_limit_exceeded_for_all_three_keys() {
    let lim = ShigureLimits {
        max_migration_vertices: 2,
        max_migration_states: 2,
        max_treewidth_bag_tuples: 2,
        ..ShigureLimits::default()
    };
    with_active_limits(&lim, || {
        let t_v = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
            name: "lim_v".into(),
            coeff_domain: CoeffDomain::Z,
            named_bridges: Some(NamedBridgesSpec {
                vertices: vec!["v0".into(), "v1".into(), "v2".into()],
                edges: vec![],
                max_width: Some(1),
                bridge_budget: None,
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
        assert!(matches!(
            solve_migration_plan_task(&t_v).verdict,
            Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
        ));

        let t_s = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
            name: "lim_s".into(),
            coeff_domain: CoeffDomain::Z,
            named_bridges: None,
            state_graph: Some(StateGraphSpec {
                states: vec![
                    StateGraphStateSpec {
                        id: "s0".into(),
                        resource: 0,
                    },
                    StateGraphStateSpec {
                        id: "s1".into(),
                        resource: 0,
                    },
                    StateGraphStateSpec {
                        id: "s2".into(),
                        resource: 0,
                    },
                ],
                edges: vec![],
                start: "s0".into(),
                goal: "s2".into(),
                max_width: 1,
            }),
            tree_groupoid: None,
            unbounded_paths: false,
            infinite_candidates: false,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        assert!(matches!(
            solve_migration_plan_task(&t_s).verdict,
            Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
        ));

        let t_t = CheckedMigrationPlanTask::validate(MigrationPlanTaskSpec {
            name: "lim_t".into(),
            coeff_domain: CoeffDomain::Z,
            named_bridges: None,
            state_graph: None,
            tree_groupoid: Some(TreeGroupoidSpec {
                steps: 0,
                vars: vec![TreeVarSpec {
                    id: "x".into(),
                    domain: vec!["a".into(), "b".into(), "c".into()],
                }],
                relations: vec![],
                cost_fns: vec![],
                bags: vec![TreeBagSpec {
                    id: "b0".into(),
                    vars: vec!["x".into()],
                }],
                tree_edges: vec![],
                groupoid: None,
            }),
            unbounded_paths: false,
            infinite_candidates: false,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        assert!(matches!(
            solve_migration_plan_task(&t_t).verdict,
            Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
        ));
    });
}
