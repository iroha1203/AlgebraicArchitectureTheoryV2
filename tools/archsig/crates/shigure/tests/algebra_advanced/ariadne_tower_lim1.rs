//! Issue #6931: アリアドネ局所消去（定理11.7）・双対極小範囲（定理11.8）・
//! 反復塔 Mittag-Leffler / lim^1 整合判定（定理13.5・命題13.7・例13.8・命題13.9）単体回帰テスト。

use archsig_shigure::algebra::ariadne::{
    AriadneMergeNode, AriadnePatchInput, compute_dual_minimal_scopes, eliminate_local_patch,
    partition_patch_vars, recover_global_kernel_basis, recover_global_solution,
    synthesize_ariadne_with_tree, verify_ariadne_global_solution,
};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::syzygy::FieldCoeff;
use archsig_shigure::algebra::tower_lim1::{
    PeriodicTowerSpec, TowerLim1Status, TowerStepSpec, analyze_periodic_tower_lim1,
};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeSet;

/// 12 パッチ・各4内部変数・境界共有変数・6候補辺を持つ単一連結成分問題を構成する。
/// 変数割当:
/// - `0..48` (patch i: `4*i .. 4*i+4`): 内部変数 X_i
/// - `48..60` (`b_0 .. b_11`): パッチ境界変数
/// - `60..66` (`e_0 .. e_5`): 候補辺（e_0..e_5: patch 0, 1, 2, 5, 8, 11 に配置）
fn build_12_patch_coupled_problem<C: FieldCoeff>(
    zero: &C,
) -> (Vec<AriadnePatchInput<C>>, Vec<usize>, usize) {
    let one = zero.one_like();
    let two = one.add_ref(&one);
    let neg_one = one.neg_ref();
    let cand_vars: Vec<usize> = (60..66).collect();
    let mut patches = Vec::with_capacity(12);

    // 欠陥は patch 0 (e_0 / e_1 で解消可) および patch 5 (e_3 または e_4+e_5 の組合せ)
    // 具体設計:
    //   patch 0: x0 - x1 = 0, x2 - x3 = 1, x0 + b0 - e0 - e1 = 2, x1 = 0 -> b0 - e0 - e1 = 2
    //   patch 1..10: x0 = b_i, x1 = x0 + 1, x2 + x3 = 3, x2 = 1; 隣接結合 b_i - b_{i+1} = 0 (except gap at 4)
    //   加えて patch 2: b2 + e2 = 2
    //   patch 5: b5 - e3 - e4 = 1
    //   patch 8: b8 + e4 - e5 = 2 (coupling via Z variables b_0..b_{11})
    // より明確にするため全 b_i = b_0 と一致させ、次の条件だけを根に残す:
    //   patch 0: b_0 - e0 - e1 = 2  (-> e0+e1+2=b_0, 実際は e0+e1+e2 = 1 かつ e3+e4 = 1 など)
    // 具体:
    // - b_i すべて b_i == b_{i+1} (全12パッチ連結)
    // - patch 0: x_{0,0} - b_0 = 0, x_{0,1} - x_{0,0} - e0 - e1 = 0, x_{0,1} = 1, x_{0,2}+x_{0,3}=2, x_{0,2}=1 -> b_0 + e0 + e1 = 1
    // - patch 2: x_{2,0} - b_2 = 0, x_{2,0} - e2 = 0 (=> b_2 = e2)
    // - patch 5: x_{5,0} - b_5 = 0, x_{5,0} + e3 + e4 = 1 (=> b_5 + e3 + e4 = 1)
    // - patch 8: x_{8,0} - b_8 = 0, x_{8,0} - e4 - e5 = 0 (=> b_8 = e4 + e5)
    // テスト:
    // 根での等式: b_0 = b_1 = ... = b_{11} := b, かつ:
    //   b + e0 + e1 = 1 (or with b=0 fix on e.g. e2 =>Wait: if b = e2, then e2 + e0 + e1 = 1, e2 + e3 + e4 = 1, e2 - e4 - e5 = 0)
    // このときの極小範囲:
    //   - S={e0, e3}: e2=0, e4=0, e5=0, e0=1, e3=1 -> すべて成立！ (min!)
    //   - S={e1, e3}: e2=0, e4=0, e5=0, e1=1, e3=1 -> 成立！ (min!)
    //   - S={e2, e4}: e0=e1=e3=e5=0 -> e2=1? Then e2+e4=1 & e2-e4=0 => e2=e4=1/2 (on Q / Fp(101), INVERTIBLE 2!) -> wait: both {e2,e4} feasible if b=e2 -> {e0,e3}, {e1,e3}, {e2,e4}, ...!
    for i in 0..12usize {
        let x0 = 4 * i;
        let x1 = x0 + 1;
        let x2 = x0 + 2;
        let x3 = x0 + 3;
        let bi = 48 + i;
        let mut vars = vec![x0, x1, x2, x3, bi];
        if i + 1 < 12 {
            vars.push(48 + i + 1);
        }
        let cand_here = match i {
            0 => vec![60, 61],
            2 => vec![62],
            5 => vec![63, 64],
            8 => vec![64, 65],
            _ => Vec::new(),
        };
        for ev in cand_here {
            if !vars.contains(&ev) {
                vars.push(ev);
            }
        }
        vars.sort_unstable();
        let pos = |g: usize| vars.iter().position(|&v| v == g).unwrap();
        let mk_row = |entries: &[(usize, C)], rhs: C| -> (Vec<C>, C) {
            let mut r = vec![zero.zero_like(); vars.len()];
            for (g, c) in entries {
                let idx = pos(*g);
                r[idx] = r[idx].add_ref(c);
            }
            (r, rhs)
        };
        let mut eqs = Vec::new();
        // 全パッチに 4 内部変数を必ず束縛する式を入れる（核が出ないよう一意決定 + X_i 検証）
        eqs.push(mk_row(
            &[(x0, one.clone()), (bi, neg_one.clone())],
            zero.zero_like(),
        ));
        eqs.push(mk_row(&[(x2, one.clone())], one.clone()));
        eqs.push(mk_row(&[(x2, one.clone()), (x3, one.clone())], two.clone()));
        match i {
            0 => {
                eqs.push(mk_row(
                    &[
                        (x1, one.clone()),
                        (x0, neg_one.clone()),
                        (60, neg_one.clone()),
                        (61, neg_one.clone()),
                    ],
                    zero.zero_like(),
                ));
                eqs.push(mk_row(&[(x1, one.clone())], one.clone()));
            }
            2 => {
                eqs.push(mk_row(
                    &[(x1, one.clone()), (x0, neg_one.clone()), (62, one.clone())],
                    zero.zero_like(),
                ));
                eqs.push(mk_row(&[(x1, one.clone())], zero.zero_like()));
            }
            5 => {
                eqs.push(mk_row(
                    &[
                        (x1, one.clone()),
                        (x0, neg_one.clone()),
                        (63, one.clone()),
                        (64, one.clone()),
                    ],
                    zero.zero_like(),
                ));
                eqs.push(mk_row(&[(x1, one.clone())], one.clone()));
            }
            8 => {
                eqs.push(mk_row(
                    &[
                        (x1, one.clone()),
                        (x0, neg_one.clone()),
                        (64, neg_one.clone()),
                        (65, neg_one.clone()),
                    ],
                    zero.zero_like(),
                ));
                eqs.push(mk_row(&[(x1, one.clone())], zero.zero_like()));
            }
            _ => {
                eqs.push(mk_row(
                    &[(x1, one.clone()), (x0, neg_one.clone())],
                    one.clone(),
                ));
            }
        }
        if i + 1 < 12 {
            eqs.push(mk_row(
                &[(bi, one.clone()), (48 + i + 1, neg_one.clone())],
                zero.zero_like(),
            ));
        }
        patches.push(AriadnePatchInput {
            patch_id: format!("patch_{i:02}"),
            var_indices: vars,
            equations: eqs,
        });
    }
    (patches, cand_vars, 66)
}

fn direct_monolithic_minimal_scopes<C: FieldCoeff>(
    patches: &[AriadnePatchInput<C>],
    cand_vars: &[usize],
    total_vars: usize,
    zero: &C,
) -> BTreeSet<Vec<usize>> {
    let k = cand_vars.len();
    let mut base_rows = Vec::new();
    let mut base_rhs = Vec::new();
    for p in patches {
        for (row, rhs) in &p.equations {
            let mut full = vec![zero.zero_like(); total_vars];
            for (&gv, c) in p.var_indices.iter().zip(row) {
                full[gv] = full[gv].add_ref(c);
            }
            base_rows.push(full);
            base_rhs.push(rhs.clone());
        }
    }
    let one = zero.one_like();
    let mut feasible_masks = Vec::new();
    for mask in 0usize..(1 << k) {
        let mut mat = base_rows.clone();
        let mut rhs = base_rhs.clone();
        for (bi, &cv) in cand_vars.iter().enumerate() {
            if (mask >> bi) & 1 == 0 {
                let mut freeze = vec![zero.zero_like(); total_vars];
                freeze[cv] = one.clone();
                mat.push(freeze);
                rhs.push(zero.zero_like());
            }
        }
        if let Ok(AffineSolutionField::Consistent { .. }) =
            solve_affine_field(&mat, &rhs, total_vars, zero)
        {
            feasible_masks.push(mask);
        }
    }
    let mut minimal = BTreeSet::new();
    for &m in &feasible_masks {
        let has_strict_sub = feasible_masks
            .iter()
            .any(|&sub| sub != m && (sub & m) == sub);
        if !has_strict_sub {
            let edges: Vec<usize> = (0..k).filter(|bi| (m >> bi) & 1 == 1).collect();
            minimal.insert(edges);
        }
    }
    minimal
}

fn run_12_patch_verification_over_field<C: FieldCoeff>(zero: &C) {
    let limits = ShigureLimits::default();
    let (patches, cand_vars, total_vars) = build_12_patch_coupled_problem(zero);
    let cand_set: BTreeSet<usize> = cand_vars.iter().copied().collect();
    let parts = partition_patch_vars(&patches, &cand_set);
    // 全12パッチの非共有内部変数（4*12 + 終端非共有b_0 = 49個）が X_i に分類される
    assert_eq!(parts.iter().map(|(x, _)| x.len()).sum::<usize>(), 49);

    let mut leaf_summaries = Vec::with_capacity(12);
    for (p, (x_vars, z_vars)) in patches.iter().zip(&parts) {
        let s = eliminate_local_patch(p, x_vars, z_vars, zero, &limits).unwrap();
        assert!(s.section_verified, "section failed for {}", p.patch_id);
        leaf_summaries.push(s);
    }

    // 1. 決定論的最小充填木
    let pub_lists: Vec<Vec<usize>> = leaf_summaries
        .iter()
        .map(|s| s.public_vars.clone())
        .collect();
    let tree_a = archsig_shigure::algebra::ariadne::build_ariadne_merge_tree(&pub_lists, &cand_set);
    let res_a =
        synthesize_ariadne_with_tree(leaf_summaries.clone(), tree_a, zero, &limits).unwrap();
    let cls_a =
        compute_dual_minimal_scopes(&patches, &res_a, &cand_vars, total_vars, zero, &limits)
            .unwrap();

    // 2. 別の括弧づけ木（左結合逐次合成木: 定理11.7 第4段階不変性検証）
    let mut tree_b = AriadneMergeNode::Leaf(0);
    let mut cur_vars: BTreeSet<usize> = leaf_summaries[0].public_vars.iter().copied().collect();
    for i in 1..12usize {
        let mut outside = cand_set.clone();
        for ls in &leaf_summaries[(i + 1)..] {
            outside.extend(ls.public_vars.iter().copied());
        }
        cur_vars.extend(leaf_summaries[i].public_vars.iter().copied());
        let mut elim = Vec::new();
        let mut rem = Vec::new();
        for v in &cur_vars {
            if outside.contains(v) {
                rem.push(*v);
            } else {
                elim.push(*v);
            }
        }
        cur_vars = rem.iter().copied().collect();
        tree_b = AriadneMergeNode::Merge {
            id: format!("lin_merge_{i}"),
            children: vec![tree_b, AriadneMergeNode::Leaf(i)],
            eliminated_vars: elim,
            public_vars: rem,
        };
    }
    let res_b = synthesize_ariadne_with_tree(leaf_summaries, tree_b, zero, &limits).unwrap();
    let cls_b =
        compute_dual_minimal_scopes(&patches, &res_b, &cand_vars, total_vars, zero, &limits)
            .unwrap();

    assert_eq!(res_a.root_equations, res_b.root_equations);
    let ariadne_scopes: BTreeSet<Vec<usize>> = cls_a
        .minimal_scopes
        .iter()
        .map(|s| s.scope_edges.clone())
        .collect();
    let b_scopes: BTreeSet<Vec<usize>> = cls_b
        .minimal_scopes
        .iter()
        .map(|s| s.scope_edges.clone())
        .collect();
    assert_eq!(ariadne_scopes, b_scopes);
    assert!(cls_a.verified && cls_b.verified);
    assert!(!cls_a.obstruction_hyperedges.is_empty());
    assert!(cls_a.obstruction_hyperedges.iter().all(|o| o.verified));
    for sc in &cls_a.minimal_scopes {
        assert!(sc.reeval_verified);
        assert!(verify_ariadne_global_solution(
            &patches,
            &sc.global_solution,
            zero
        ));
    }

    // 3. 大域直接求解との完全一致確認
    let mono_scopes = direct_monolithic_minimal_scopes(&patches, &cand_vars, total_vars, zero);
    assert_eq!(
        ariadne_scopes, mono_scopes,
        "Ariadne scopes must equal monolithic solving"
    );

    // 4. 大域解と核基底復元も一致することを確認（全辺開放下）
    let root_n = res_a.root_vars.len();
    let r_mat: Vec<Vec<C>> = res_a
        .root_equations
        .iter()
        .map(|(r, _)| r.clone())
        .collect();
    let r_rhs: Vec<C> = res_a
        .root_equations
        .iter()
        .map(|(_, b)| b.clone())
        .collect();
    if let AffineSolutionField::Consistent {
        particular,
        kernel_basis,
        ..
    } = solve_affine_field(&r_mat, &r_rhs, root_n, zero).unwrap()
    {
        let g_sol = recover_global_solution(&res_a, total_vars, &particular, zero).unwrap();
        assert!(verify_ariadne_global_solution(&patches, &g_sol, zero));
        let g_ker = recover_global_kernel_basis(&res_a, total_vars, &kernel_basis, zero).unwrap();
        assert_eq!(g_ker.len(), kernel_basis.len());
    } else {
        panic!("root system must be consistent");
    }
}

#[test]
fn issue6931_ariadne_12_patches_dual_minimal_scopes_and_tree_invariance() {
    run_12_patch_verification_over_field(&Rat::zero());
    let fp101 = FpElem::zero(BigUint::from(101u64)).unwrap();
    run_12_patch_verification_over_field(&fp101);
}

#[test]
fn issue6931_tower_lim1_prop13_7_ex13_8_prop13_9_and_2d_matrix() {
    let limits = ShigureLimits::default();
    let z_lit = |v: i64| ScalarLit::int(BigInt::from(v));

    // 1. 第13章 命題 13.7: c_{2j} - 2 c_{2j+1} = 1, c_{2j+1} - 2 c_{2j+2} = 0 over Z
    let prop13_7 = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![
            TowerStepSpec {
                matrix: vec![vec![z_lit(2)]],
                forcing: vec![z_lit(1)],
            },
            TowerStepSpec {
                matrix: vec![vec![z_lit(2)]],
                forcing: vec![z_lit(0)],
            },
        ],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_13_7 = analyze_periodic_tower_lim1(&prop13_7, &limits).unwrap();
    assert!(rep_13_7.finite_stages_solvable);
    assert!(rep_13_7.finite_stage_witnesses_verified);
    assert!(!rep_13_7.mittag_leffler_holds);
    assert!(rep_13_7.is_obstructed());
    assert_eq!(
        rep_13_7.lim1_status,
        TowerLim1Status::ObstructionDetected {
            prime: 2,
            cech_torsion_order: 3,
            residue_class: "-1/3".to_owned(),
            cech_cover: ("D(2)".to_owned(), "D(3)".to_owned()),
            projection_vector: vec!["1".to_owned()],
            scaling_factor: "4".to_owned(),
            verified: true,
        }
    );

    // 2. 2D ブロック・結合整数行列表現での lim^1 障害（座標 0 で M=2 拡大、座標 1 で定常）
    let matrix_2d = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 2,
        period_steps: vec![
            TowerStepSpec {
                matrix: vec![vec![z_lit(2), z_lit(0)], vec![z_lit(1), z_lit(1)]],
                forcing: vec![z_lit(1), z_lit(0)],
            },
            TowerStepSpec {
                matrix: vec![vec![z_lit(2), z_lit(0)], vec![z_lit(0), z_lit(1)]],
                forcing: vec![z_lit(0), z_lit(0)],
            },
        ],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_2d = analyze_periodic_tower_lim1(&matrix_2d, &limits).unwrap();
    assert!(rep_2d.finite_stages_solvable);
    assert!(!rep_2d.mittag_leffler_holds);
    assert!(rep_2d.is_obstructed());

    // 3. ML 不成立でも a_n = 0 のときは大域解 c_n = 0 が唯一存在し非一意の証拠を誤生成しないこと
    let zero_forcing = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(2)]],
            forcing: vec![z_lit(0)],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_zero = analyze_periodic_tower_lim1(&zero_forcing, &limits).unwrap();
    assert!(!rep_zero.mittag_leffler_holds);
    assert!(!rep_zero.is_obstructed());
    assert!(matches!(
        rep_zero.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            unique_global_extension: true,
            non_uniqueness_witness: None,
            verified: true,
            ..
        }
    ));

    // 4. 第13章 例 13.8: free_tail_dim = 1 -> lim^1 = 0 だが finite_determination_stage = None（本体座標は固定・末尾のみ変動）
    let ex_13_8 = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(1)]],
            forcing: vec![z_lit(0)],
        }],
        free_tail_dim: 1,
        degreewise_surjective: true,
    };
    let rep_13_8 = analyze_periodic_tower_lim1(&ex_13_8, &limits).unwrap();
    assert!(rep_13_8.mittag_leffler_holds);
    match rep_13_8.lim1_status {
        TowerLim1Status::VanishesGlobalExists {
            finite_determination_stage,
            unique_global_extension,
            non_uniqueness_witness,
            verified,
            ..
        } => {
            assert_eq!(finite_determination_stage, None);
            assert!(!unique_global_extension);
            assert_eq!(
                non_uniqueness_witness,
                Some((
                    vec!["0".to_owned(), "0".to_owned()],
                    vec!["0".to_owned(), "1".to_owned()]
                ))
            );
            assert!(verified);
        }
        other => panic!("expected VanishesGlobalExists for Ex 13.8, got {other:?}"),
    }

    // tail のみ自由（kernel_basis 空、M=0, free_tail_dim=1）では本体座標 0..d を固定し tail だけ変えること
    let ex_tail_only = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(0)]],
            forcing: vec![z_lit(0)],
        }],
        free_tail_dim: 1,
        degreewise_surjective: true,
    };
    let rep_tail_only = analyze_periodic_tower_lim1(&ex_tail_only, &limits).unwrap();
    assert!(matches!(
        rep_tail_only.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            finite_determination_stage: None,
            unique_global_extension: false,
            non_uniqueness_witness: Some((ref a, ref b)),
            verified: true,
            ..
        } if a == &vec!["0".to_owned(), "0".to_owned()] && b == &vec!["0".to_owned(), "1".to_owned()]
    ));

    // 5. 第13章 命題 13.9: ユニモジュラ Z 遷移 (M = -1, a = 2) ＋ 非周期シフト (M = 1, a = 1)
    let prop_13_9_z = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(-1)]],
            forcing: vec![z_lit(2)],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_13_9 = analyze_periodic_tower_lim1(&prop_13_9_z, &limits).unwrap();
    assert!(rep_13_9.mittag_leffler_holds);
    assert!(matches!(
        rep_13_9.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            finite_determination_stage: Some(0),
            unique_global_extension: true,
            verified: true,
            ..
        }
    ));

    let q_zero_lit = ScalarLit::rat(BigInt::from(0), BigInt::from(1)).unwrap();
    let q_one_lit = ScalarLit::rat(BigInt::from(1), BigInt::from(1)).unwrap();
    let q_nilpotent = PeriodicTowerSpec {
        domain: CoeffDomain::Q,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![q_zero_lit.clone()]],
            forcing: vec![q_zero_lit.clone()],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_qnil = analyze_periodic_tower_lim1(&q_nilpotent, &limits).unwrap();
    assert!(matches!(
        rep_qnil.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            finite_determination_stage: Some(0),
            unique_global_extension: true,
            non_uniqueness_witness: None,
            verified: true,
            ..
        }
    ));

    let shift_z = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(1)]],
            forcing: vec![z_lit(1)],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_shift_z = analyze_periodic_tower_lim1(&shift_z, &limits).unwrap();
    assert!(matches!(
        rep_shift_z.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            ref periodic_solution,
            finite_determination_stage: Some(0),
            unique_global_extension: true,
            verified: true,
            ..
        } if periodic_solution.is_empty()
    ));

    let shift_q = PeriodicTowerSpec {
        domain: CoeffDomain::Q,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![q_one_lit.clone()]],
            forcing: vec![q_one_lit],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    let rep_shift_q = analyze_periodic_tower_lim1(&shift_q, &limits).unwrap();
    assert!(matches!(
        rep_shift_q.lim1_status,
        TowerLim1Status::VanishesGlobalExists {
            ref periodic_solution,
            finite_determination_stage: Some(0),
            unique_global_extension: true,
            verified: true,
            ..
        } if periodic_solution.is_empty()
    ));

    // Case B 反例: mu=6 (複合素因子) および diag(5,4) では不正確な単一素因子カバーを返さない
    let composite_mu = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 1,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(6)]],
            forcing: vec![z_lit(1)],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    assert!(
        !analyze_periodic_tower_lim1(&composite_mu, &limits)
            .unwrap()
            .is_obstructed()
    );

    let mixed_diag = PeriodicTowerSpec {
        domain: CoeffDomain::Z,
        stage_dim: 2,
        period_steps: vec![TowerStepSpec {
            matrix: vec![vec![z_lit(5), z_lit(0)], vec![z_lit(0), z_lit(4)]],
            forcing: vec![z_lit(1), z_lit(1)],
        }],
        free_tail_dim: 0,
        degreewise_surjective: true,
    };
    assert!(
        !analyze_periodic_tower_lim1(&mixed_diag, &limits)
            .unwrap()
            .is_obstructed()
    );

    // duplicate var_indices は静かに上書きせず明示エラー
    let dup_patch = AriadnePatchInput {
        patch_id: "dup".to_owned(),
        var_indices: vec![0, 0],
        equations: vec![(vec![Rat::from_int(1), Rat::from_int(1)], Rat::zero())],
    };
    assert!(eliminate_local_patch(&dup_patch, &[0], &[], &Rat::zero(), &limits).is_err());

    // 6. 次数別全射前提が false の場合は近似せず Undetermined
    let non_surj = PeriodicTowerSpec {
        degreewise_surjective: false,
        ..prop13_7
    };
    let rep_ns = analyze_periodic_tower_lim1(&non_surj, &limits).unwrap();
    assert!(matches!(
        rep_ns.lim1_status,
        TowerLim1Status::Undetermined { .. }
    ));
}

#[test]
fn issue7012_tower_identity_and_non_uniqueness_across_z_q_fp() {
    let limits = ShigureLimits::default();
    let z_lit = |v: i64| ScalarLit::int(BigInt::from(v));
    let p5 = BigUint::from(5u32);
    let domains: Vec<(CoeffDomain, ScalarLit, ScalarLit)> = vec![
        (CoeffDomain::Z, z_lit(1), z_lit(0)),
        (
            CoeffDomain::Q,
            ScalarLit::rat(BigInt::from(1), BigInt::from(1)).unwrap(),
            ScalarLit::rat(BigInt::from(0), BigInt::from(1)).unwrap(),
        ),
        (
            CoeffDomain::Fp(p5.clone()),
            ScalarLit::fp(BigInt::from(1), p5.clone()).unwrap(),
            ScalarLit::fp(BigInt::from(0), p5).unwrap(),
        ),
    ];

    for (dom, one, zero) in domains {
        // 1. 恒等対応（free_tail_dim = 0）: 有限決定段 0、一意延長 true、非一意証人なし
        let id_spec = PeriodicTowerSpec {
            domain: dom.clone(),
            stage_dim: 1,
            period_steps: vec![TowerStepSpec {
                matrix: vec![vec![one.clone()]],
                forcing: vec![zero.clone()],
            }],
            free_tail_dim: 0,
            degreewise_surjective: true,
        };
        let id_rep = analyze_periodic_tower_lim1(&id_spec, &limits).unwrap();
        assert!(
            matches!(
                id_rep.lim1_status,
                TowerLim1Status::VanishesGlobalExists {
                    finite_determination_stage: Some(0),
                    unique_global_extension: true,
                    non_uniqueness_witness: None,
                    verified: true,
                    ..
                }
            ),
            "identity tower over {dom:?} failed: {id_rep:?}"
        );
        assert!(
            id_rep
                .math_clauses
                .contains(&archsig_shigure::ir::provenance::MathClause::AatCh13Prop13Dot9),
            "bijective identity tower must attribute Prop 13.9: {:?}",
            id_rep.math_clauses
        );

        // 2. 特異非冪零 2x2 射影 diag(1, 0)（free_tail_dim = 0）: 安定像上で単射なので第0段から一意延長（遷移非全単射のため命題13.9は非帰属）
        let proj_spec = PeriodicTowerSpec {
            domain: dom.clone(),
            stage_dim: 2,
            period_steps: vec![TowerStepSpec {
                matrix: vec![
                    vec![one.clone(), zero.clone()],
                    vec![zero.clone(), zero.clone()],
                ],
                forcing: vec![zero.clone(), zero.clone()],
            }],
            free_tail_dim: 0,
            degreewise_surjective: true,
        };
        let proj_rep = analyze_periodic_tower_lim1(&proj_spec, &limits).unwrap();
        assert!(
            matches!(
                proj_rep.lim1_status,
                TowerLim1Status::VanishesGlobalExists {
                    finite_determination_stage: Some(0),
                    unique_global_extension: true,
                    non_uniqueness_witness: None,
                    verified: true,
                    ..
                }
            ),
            "projection tower over {dom:?} failed: {proj_rep:?}"
        );
        assert!(
            !proj_rep
                .math_clauses
                .contains(&archsig_shigure::ir::provenance::MathClause::AatCh13Prop13Dot9),
            "non-bijective singular projection must not attribute Prop 13.9: {:?}",
            proj_rep.math_clauses
        );

        // 3. 自由末尾次元あり（例13.8 型）: 非一意証人の両枝が第0段本体座標で一致し末尾のみで分岐
        let tail_spec = PeriodicTowerSpec {
            domain: dom.clone(),
            stage_dim: 1,
            period_steps: vec![TowerStepSpec {
                matrix: vec![vec![one]],
                forcing: vec![zero],
            }],
            free_tail_dim: 1,
            degreewise_surjective: true,
        };
        let tail_rep = analyze_periodic_tower_lim1(&tail_spec, &limits).unwrap();
        assert!(
            !tail_rep
                .math_clauses
                .contains(&archsig_shigure::ir::provenance::MathClause::AatCh13Prop13Dot7)
                && !tail_rep
                    .math_clauses
                    .contains(&archsig_shigure::ir::provenance::MathClause::AatCh13Prop13Dot9),
            "Ex 13.8 non-unique global existence must not attribute Prop 13.7 or Prop 13.9: {:?}",
            tail_rep.math_clauses
        );
        match tail_rep.lim1_status {
            TowerLim1Status::VanishesGlobalExists {
                finite_determination_stage,
                unique_global_extension,
                non_uniqueness_witness: Some((a, b)),
                verified,
                ..
            } => {
                assert_eq!(finite_determination_stage, None);
                assert!(!unique_global_extension);
                assert!(verified);
                assert_eq!(
                    a[..1],
                    b[..1],
                    "same finite stage base must match for {dom:?}"
                );
                assert_ne!(a[1..], b[1..], "tail extension must diverge for {dom:?}");
            }
            other => panic!("expected non-unique witness for {dom:?}, got {other:?}"),
        }
    }
}
