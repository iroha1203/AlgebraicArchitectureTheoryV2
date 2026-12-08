//! Issue #6932: ガード付き部分操作全域化商・保存切断・情報損失・自然性・
//! holonomy 中心化群・$H^2(H, K)$ 群切断単体テスト（例 9.3, 9.9, 9.16, 9.22, 9.24, 15.9, 15.13）。

use crate::algebra::holonomy_h2::{
    GroupSectionStatus, ProtocolEdgeSpec, ReversibleProtocolSpec, VisibleSymGenSpec,
    analyze_holonomy_and_h2,
};
use crate::algebra::quotient_norm::{
    PartialConflictReason, PartialOpSystem, PartialUnaryOp, analyze_normalization_section,
    analyze_totalized_quotient,
};
use crate::limits::ShigureLimits;

#[test]
fn issue6932_quotient_partial_ops_normalization_info_loss_and_naturality() {
    let limits = ShigureLimits::default();

    // 1. 例 9.3: 現在観測 o(0) == o(1) だが操作 e 後に観測が割れる -> 最短分離語 ["e"]
    let ex9_3 = PartialOpSystem {
        states: vec!["0".to_owned(), "1".to_owned(), "2".to_owned()],
        obs: vec!["0".to_owned(), "0".to_owned(), "1".to_owned()],
        ops: vec![PartialUnaryOp {
            name: "e".to_owned(),
            transitions: vec![Some(0), Some(2), Some(2)],
        }],
        requests: vec![(0, 1)],
    };
    let rep9_3 = analyze_totalized_quotient(&ex9_3, &limits).unwrap();
    assert!(!rep9_3.interval_nonempty);
    assert!(rep9_3.quotient_verified);
    let cx9_3 = rep9_3.conflict.expect("Ex 9.3 must emit conflict");
    assert_eq!(cx9_3.reason, PartialConflictReason::ObservationMismatch);
    assert_eq!(cx9_3.word, vec!["e".to_owned()]);
    assert_eq!(cx9_3.lhs_obs.as_deref(), Some("0"));
    assert_eq!(cx9_3.rhs_obs.as_deref(), Some("1"));

    // 2. 例 9.22: when ガード定義域 D_e={x} で x ~ y 要求 -> 構成 9.19 全域化で bot と衝突
    let ex9_22 = PartialOpSystem {
        states: vec!["x".to_owned(), "y".to_owned()],
        obs: vec!["ok".to_owned(), "ok".to_owned()],
        ops: vec![PartialUnaryOp {
            name: "step".to_owned(),
            transitions: vec![Some(0), None],
        }],
        requests: vec![(0, 1)],
    };
    let rep9_22 = analyze_totalized_quotient(&ex9_22, &limits).unwrap();
    assert!(rep9_22.has_partial_ops);
    assert!(!rep9_22.interval_nonempty);
    assert!(!rep9_22.domain_preserved_and_reflected);
    assert!(rep9_22.quotient_verified);
    let cx9_22 = rep9_22.conflict.expect("Ex 9.22 must detect domain mismatch");
    assert_eq!(cx9_22.reason, PartialConflictReason::GuardDomainMismatch);
    assert_eq!(cx9_22.word, vec!["step".to_owned()]);
    assert!(cx9_22.lhs_defined && !cx9_22.rhs_defined);

    // 3. 例 9.9: 交換 T(0)=1, T(1)=0 -> 商修復は存在するが保存切断なし
    let ex9_9 = PartialOpSystem {
        states: vec!["s0".to_owned(), "s1".to_owned()],
        obs: vec!["v".to_owned(), "v".to_owned()],
        ops: vec![PartialUnaryOp {
            name: "toggle".to_owned(),
            transitions: vec![Some(1), Some(0)],
        }],
        requests: vec![(0, 1)],
    };
    let q9_9 = analyze_totalized_quotient(&ex9_9, &limits).unwrap();
    assert!(q9_9.interval_nonempty);
    assert!(q9_9.quotient_verified);
    let n9_9 =
        analyze_normalization_section(&ex9_9, &q9_9.req_congruence_classes, None, &limits).unwrap();
    assert!(!n9_9.section_exists);
    assert!(n9_9.verified);
    assert_eq!(
        n9_9.section_obstruction.as_ref().map(|o| o.op_name.as_str()),
        Some("toggle")
    );

    // 4. 例 15.9: 3点恒等操作で定数正規化 -> 切断存在・|K_Y| = 2（不可視タグ置換情報損失）
    let ex15_9 = PartialOpSystem {
        states: vec!["a0".to_owned(), "a1".to_owned(), "a2".to_owned()],
        obs: vec!["c".to_owned(), "c".to_owned(), "c".to_owned()],
        ops: vec![PartialUnaryOp {
            name: "id".to_owned(),
            transitions: vec![Some(0), Some(1), Some(2)],
        }],
        requests: vec![(0, 1), (1, 2)],
    };
    let q15_9 = analyze_totalized_quotient(&ex15_9, &limits).unwrap();
    assert!(q15_9.interval_nonempty);
    let n15_9 =
        analyze_normalization_section(&ex15_9, &q15_9.req_congruence_classes, None, &limits)
            .unwrap();
    assert!(n15_9.section_exists);
    assert!(n15_9.verified);
    assert_eq!(n15_9.endpoint_obs_kernel_size, 2);
    assert!(n15_9.info_loss_witness.is_some());

    // 5. 例 15.13: 端点依存タグ交換 h(x,eps)=(x,eps^x) が正規化 N(x,eps)=(0,eps) と非可換 (h(N(a)) != N(h(a)))
    // 状態符号: (x, eps) -> 2*x + eps (0..4)
    let mut states_15_13 = Vec::with_capacity(4);
    let mut h_map = Vec::with_capacity(4);
    for x in 0..2 {
        for eps in 0..2 {
            states_15_13.push(format!("({x},{eps})"));
            h_map.push(2 * x + (eps ^ x));
        }
    }
    let ex15_13 = PartialOpSystem {
        states: states_15_13,
        obs: vec!["const".to_owned(); 4],
        ops: vec![PartialUnaryOp {
            name: "id_op".to_owned(),
            transitions: (0..4).map(Some).collect(),
        }],
        requests: vec![],
    };
    let classes_15_13 = vec![vec![0, 2], vec![1, 3]];
    let n15_13 = analyze_normalization_section(&ex15_13, &classes_15_13, Some(&h_map), &limits)
        .unwrap();
    assert!(n15_13.section_exists);
    assert_eq!(n15_13.naturality_holds, Some(false));
    let nw = n15_13.naturality_witness.expect("Ex 15.13 naturality must break");
    assert_ne!(nw.h_of_n, nw.n_of_h);
}

#[test]
fn issue6932_holonomy_lifts_abelian_h2_nonabelian_k_and_root_invariance() {
    let limits = ShigureLimits::default();

    // 1. 例 9.16: C4 -> C2 型フェイルオーバー (V={0,1}, T_e=id, T_f=swap, g^2=1)
    let ex9_16 = ReversibleProtocolSpec {
        vertices: vec!["primary".to_owned(), "standby".to_owned()],
        fibers: vec![
            vec!["0".to_owned(), "1".to_owned()],
            vec!["0".to_owned(), "1".to_owned()],
        ],
        edges: vec![
            ProtocolEdgeSpec {
                name: "e".to_owned(),
                src: 0,
                dst: 1,
                bijection: vec![0, 1],
            },
            ProtocolEdgeSpec {
                name: "f".to_owned(),
                src: 1,
                dst: 0,
                bijection: vec![1, 0],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "swap".to_owned(),
            vertex_perm: vec![1, 0],
            edge_perm: vec![1, 0],
        }],
    };
    let rep9_16 = analyze_holonomy_and_h2(&ex9_16, &limits).unwrap();
    assert_eq!(rep9_16.visible_group_order, 2);
    assert_eq!(rep9_16.vertical_group_order, 2);
    assert!(rep9_16.vertical_group_abelian);
    assert!(rep9_16.all_elements_liftable);
    assert!(rep9_16.verified);
    assert!(rep9_16.is_obstructed());
    match rep9_16.section_status {
        GroupSectionStatus::H2Obstruction {
            failing_word,
            cocycle_method,
            ..
        } => {
            assert_eq!(failing_word, vec!["swap".to_owned(), "swap".to_owned()]);
            assert_eq!(cocycle_method, "abelian_snf_h2");
        }
        other => panic!("expected H2Obstruction for Ex 9.16, got {other:?}"),
    }

    // 2. 命題 9.15 根・全域木不変性: 頂点順序を入れ替えて根を変えても同一判定になる
    let ex9_16_reordered = ReversibleProtocolSpec {
        vertices: vec!["standby".to_owned(), "primary".to_owned()],
        fibers: vec![
            vec!["0".to_owned(), "1".to_owned()],
            vec!["0".to_owned(), "1".to_owned()],
        ],
        edges: vec![
            ProtocolEdgeSpec {
                name: "e".to_owned(),
                src: 1,
                dst: 0,
                bijection: vec![0, 1],
            },
            ProtocolEdgeSpec {
                name: "f".to_owned(),
                src: 0,
                dst: 1,
                bijection: vec![1, 0],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "swap".to_owned(),
            vertex_perm: vec![1, 0],
            edge_perm: vec![1, 0],
        }],
    };
    let rep_re = analyze_holonomy_and_h2(&ex9_16_reordered, &limits).unwrap();
    assert!(rep_re.is_obstructed());
    assert_eq!(rep_re.visible_group_order, rep9_16.visible_group_order);
    assert_eq!(rep_re.vertical_group_order, rep9_16.vertical_group_order);

    // 3. 例 9.24 後半: S_3 -> C_2 (ねじれ共役 alpha_g(b) = -b on K=C_3 => SplitExists, H^0=1, H^1=1)
    let ex9_24_s3 = ReversibleProtocolSpec {
        vertices: vec!["r".to_owned(), "a".to_owned(), "b".to_owned()],
        fibers: vec![vec!["0".into(), "1".into(), "2".into()]; 3],
        edges: vec![
            ProtocolEdgeSpec {
                name: "e_a".to_owned(),
                src: 0,
                dst: 1,
                bijection: vec![0, 1, 2],
            },
            ProtocolEdgeSpec {
                name: "e_b".to_owned(),
                src: 0,
                dst: 2,
                bijection: vec![0, 1, 2],
            },
            ProtocolEdgeSpec {
                name: "rot".to_owned(),
                src: 1,
                dst: 2,
                bijection: vec![1, 2, 0],
            },
            ProtocolEdgeSpec {
                name: "rot_inv".to_owned(),
                src: 2,
                dst: 1,
                bijection: vec![2, 0, 1],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "flip".to_owned(),
            vertex_perm: vec![0, 2, 1],
            edge_perm: vec![1, 0, 3, 2],
        }],
    };
    let rep_s3 = analyze_holonomy_and_h2(&ex9_24_s3, &limits).unwrap();
    assert_eq!(rep_s3.visible_group_order, 2);
    assert_eq!(rep_s3.vertical_group_order, 3);
    assert!(rep_s3.vertical_group_abelian);
    assert!(rep_s3.verified);
    match rep_s3.section_status {
        GroupSectionStatus::SplitExists {
            h0_order, h1_order, ..
        } => {
            assert_eq!(h0_order, Some(1));
            assert_eq!(h1_order, Some(1));
        }
        other => panic!("expected SplitExists for Ex 9.24 S3 -> C2, got {other:?}"),
    }

    // 4. 非可換核 K = S_3 での個別持ち上げ・直接コサイクル検査（自明ループ + 対称交換 =>SplitExists）
    let nonabelian_k = ReversibleProtocolSpec {
        vertices: vec!["n0".to_owned(), "n1".to_owned()],
        fibers: vec![vec!["0".into(), "1".into(), "2".into()]; 2],
        edges: vec![
            ProtocolEdgeSpec {
                name: "e0".to_owned(),
                src: 0,
                dst: 1,
                bijection: vec![0, 1, 2],
            },
            ProtocolEdgeSpec {
                name: "e1".to_owned(),
                src: 1,
                dst: 0,
                bijection: vec![0, 1, 2],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "swap".to_owned(),
            vertex_perm: vec![1, 0],
            edge_perm: vec![1, 0],
        }],
    };
    let rep_na = analyze_holonomy_and_h2(&nonabelian_k, &limits).unwrap();
    assert_eq!(rep_na.vertical_group_order, 6);
    assert!(!rep_na.vertical_group_abelian);
    assert!(rep_na.verified);
    assert!(matches!(
        rep_na.section_status,
        GroupSectionStatus::SplitExists { .. }
    ));

    // 5. 多因子可換群 K = C_4 x C_2 (r = 2 合成・コセット持ち上げ) + H^2 障害
    let c4_x_c2 = ReversibleProtocolSpec {
        vertices: vec![
            "a0".into(),
            "a1".into(),
            "b0".into(),
            "b1".into(),
        ],
        fibers: vec![
            vec!["0".into(), "1".into(), "2".into(), "3".into()],
            vec!["0".into(), "1".into(), "2".into(), "3".into()],
            vec!["0".into(), "1".into()],
            vec!["0".into(), "1".into()],
        ],
        edges: vec![
            ProtocolEdgeSpec {
                name: "ea".into(),
                src: 0,
                dst: 1,
                bijection: vec![0, 1, 2, 3],
            },
            ProtocolEdgeSpec {
                name: "fa".into(),
                src: 1,
                dst: 0,
                bijection: vec![1, 2, 3, 0],
            },
            ProtocolEdgeSpec {
                name: "eb".into(),
                src: 2,
                dst: 3,
                bijection: vec![0, 1],
            },
            ProtocolEdgeSpec {
                name: "fb".into(),
                src: 3,
                dst: 2,
                bijection: vec![1, 0],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "flip".into(),
            vertex_perm: vec![1, 0, 3, 2],
            edge_perm: vec![1, 0, 3, 2],
        }],
    };
    let rep_c4c2 = analyze_holonomy_and_h2(&c4_x_c2, &limits).unwrap();
    assert_eq!(rep_c4c2.vertical_group_order, 8);
    assert!(rep_c4c2.vertical_group_abelian);
    assert!(rep_c4c2.verified);
    assert!(matches!(
        rep_c4c2.section_status,
        GroupSectionStatus::H2Obstruction { .. }
    ));

    // 6. 非可換核 K = S_3 x C_2 での H^2 障害（solve_nonabelian_cocycle -> exists = false）
    let nonabelian_obst = ReversibleProtocolSpec {
        vertices: vec![
            "a0".into(),
            "a1".into(),
            "b0".into(),
            "b1".into(),
        ],
        fibers: vec![
            vec!["0".into(), "1".into(), "2".into()],
            vec!["0".into(), "1".into(), "2".into()],
            vec!["0".into(), "1".into()],
            vec!["0".into(), "1".into()],
        ],
        edges: vec![
            ProtocolEdgeSpec {
                name: "ea0".into(),
                src: 0,
                dst: 1,
                bijection: vec![0, 1, 2],
            },
            ProtocolEdgeSpec {
                name: "ea1".into(),
                src: 1,
                dst: 0,
                bijection: vec![0, 1, 2],
            },
            ProtocolEdgeSpec {
                name: "eb0".into(),
                src: 2,
                dst: 3,
                bijection: vec![0, 1],
            },
            ProtocolEdgeSpec {
                name: "eb1".into(),
                src: 3,
                dst: 2,
                bijection: vec![1, 0],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "swap".into(),
            vertex_perm: vec![1, 0, 3, 2],
            edge_perm: vec![1, 0, 3, 2],
        }],
    };
    let rep_na_bad = analyze_holonomy_and_h2(&nonabelian_obst, &limits).unwrap();
    assert_eq!(rep_na_bad.vertical_group_order, 12);
    assert!(!rep_na_bad.vertical_group_abelian);
    assert!(rep_na_bad.verified);
    assert!(matches!(
        rep_na_bad.section_status,
        GroupSectionStatus::H2Obstruction { .. }
    ));

    // 7. 成分置換・個別リフト不可 (IndividualLiftFailed) + 事前合同不整合拒否
    let ind_fail = ReversibleProtocolSpec {
        vertices: vec!["u".into(), "v".into()],
        fibers: vec![vec!["0".into(), "1".into(), "2".into()]; 2],
        edges: vec![
            ProtocolEdgeSpec {
                name: "loop_u".into(),
                src: 0,
                dst: 0,
                bijection: vec![1, 0, 2],
            },
            ProtocolEdgeSpec {
                name: "loop_v".into(),
                src: 1,
                dst: 1,
                bijection: vec![1, 2, 0],
            },
        ],
        visible_generators: vec![VisibleSymGenSpec {
            name: "cross".into(),
            vertex_perm: vec![1, 0],
            edge_perm: vec![1, 0],
        }],
    };
    let rep_ind = analyze_holonomy_and_h2(&ind_fail, &limits).unwrap();
    assert!(!rep_ind.all_elements_liftable);
    assert!(matches!(
        rep_ind.section_status,
        GroupSectionStatus::IndividualLiftFailed { .. }
    ));

    let bad_part_sys = PartialOpSystem {
        states: vec!["s0".into(), "s1".into(), "s2".into()],
        obs: vec!["ok".into(), "ok".into(), "bad".into()],
        ops: vec![PartialUnaryOp {
            name: "f".into(),
            transitions: vec![Some(0), Some(2), Some(2)],
        }],
        requests: vec![],
    };
    assert!(
        analyze_normalization_section(&bad_part_sys, &[vec![0, 1], vec![2]], None, &limits)
            .is_err()
    );
}
