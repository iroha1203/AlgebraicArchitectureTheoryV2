//! `plan-obs`（`--goal detect|decide|repair|identify`・`--observe`・`--adaptive`・`--from-trace`・`verify --all-words --op`）領域 E2E テスト。

use crate::common::evidence::{jbool, jget, jnat, jstr, load_evidence_json as load_evidence};
use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, Verdict, WireJson, WireJsonExt};

/// AC4(1) B1: SHIGURE 第6章 2 項目出金（1,1 / 1,2 / 1,3 Gwei＋入口追加）に対する
/// `--goal detect|decide|repair|identify` の割れファイバー数・最小費用選択比較。
#[test]
fn ac4_1_b1_goal_comparison_paper_ch6_two_withdrawal_table() -> TRes {
    let ws = TempWs::new("ac4_b1_withdrawal")?;
    let schema = r#"
schema WithdrawS version 1 {
  entity Wallet "two-item withdrawal diagnostic state" {
    fa: Z "fault on item A (0 or 1)";
    fb: Z "fault on item B (0 or 1)";
    entry_tag: Z "internal entry tag (0 or 1)";
    fix_a: Z "repair toggle for A (0 or 1)";
    fix_b: Z "repair toggle for B (0 or 1)";
  }
}
"#;
    let law = r#"
law WithdrawL using WithdrawS {
  invariant required item_a_ok(w: Wallet) { w.fa == w.fix_a }
  invariant required item_b_ok(w: Wallet) { w.fb == w.fix_b }

  view probe_1_1(w: Wallet): Z observe_cost 2 = 1 * w.fa + 1 * w.fb;
  view probe_1_2(w: Wallet): Z observe_cost 3 = 1 * w.fa + 2 * w.fb;
  view probe_1_3_entry(w: Wallet): Z observe_cost 5 = 1 * w.fa + 3 * w.fb + 10 * w.entry_tag;

  change repair_wallet(w: Wallet) {
    allow w.fix_a = 0 cost 0;
    allow w.fix_a = 1 cost 1;
    allow w.fix_b = 0 cost 0;
    allow w.fix_b = 1 cost 1;
  }
}
"#;
    let map = r#"
archmap WithdrawM using WithdrawS {
  origin o0 observed via static_analysis @ "src/wallet.rs:1-5";
  origin p proposed via llm_candidate note "fault hypothesis";

  snapshot s0 by o0 {
    subject w0: Wallet { fa = 0; fb = 0; entry_tag = 0; fix_a = 0; fix_b = 0; }
  }

  interpretation faults on s0 {
    branch normal      by p { w0.fa = 0; w0.fb = 0; w0.entry_tag = 0; }
    branch normal_alt  by p { w0.fa = 0; w0.fb = 0; w0.entry_tag = 1; }
    branch fault_a     by p { w0.fa = 1; w0.fb = 0; w0.entry_tag = 0; }
    branch fault_b     by p { w0.fa = 0; w0.fb = 1; w0.entry_tag = 0; }
    branch fault_both  by p { w0.fa = 1; w0.fb = 1; w0.entry_tag = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    let run_goal = |goal: &str| -> TRes<(archsig_ir::ResponseEnvelope, WireJson)> {
        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "faults",
                "--change",
                "WithdrawL.repair_wallet",
                "--expose",
                "probe_1_1",
                "--expose",
                "probe_1_2",
                "--expose",
                "probe_1_3_entry",
                "--goal",
                goal,
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "goal={goal} stderr={} stdout={}",
            out.stderr, out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Established);
        let ev = load_evidence(&ws, &env);
        Ok((env, ev))
    };

    fn find_cond<'a>(ev: &'a WireJson, substr: &str) -> &'a WireJson {
        let conds = jget(
            jget(jget(ev, "certificates").unwrap(), "goal_comparison").unwrap(),
            "conditions",
        )
        .unwrap();
        let WireJson::Arr(arr) = conds else {
            panic!("conditions not array");
        };
        arr.iter()
            .find(|c| {
                !jbool(jget(c, "is_combined").unwrap()).unwrap()
                    && jstr(jget(c, "condition").unwrap())
                        .unwrap()
                        .contains(substr)
            })
            .unwrap_or_else(|| panic!("condition containing `{substr}` not found in {conds:?}"))
    }

    // 1. detect: probe_1_1 (cost 2) separates normal vs abnormal (0 splits) and wins!
    let (_env_det, ev_det) = run_goal("detect")?;
    let gc_det = jget(jget(&ev_det, "certificates").unwrap(), "goal_comparison").unwrap();
    assert_eq!(jstr(jget(gc_det, "min_cost").unwrap()), Some("2"));
    assert_eq!(
        jnat(jget(find_cond(&ev_det, "probe_1_1"), "split_fiber_count").unwrap()),
        Some(0)
    );
    assert_eq!(
        jbool(jget(find_cond(&ev_det, "probe_1_1"), "goal_satisfied").unwrap()),
        Some(true)
    );

    // 2. decide: probe_1_1 has 1 split ({fault_a, fault_b}), probe_1_2 (cost 3) has 0 splits and wins!
    let (_env_dec, ev_dec) = run_goal("decide")?;
    let gc_dec = jget(jget(&ev_dec, "certificates").unwrap(), "goal_comparison").unwrap();
    assert_eq!(jstr(jget(gc_dec, "min_cost").unwrap()), Some("3"));
    assert_eq!(
        jnat(jget(find_cond(&ev_dec, "probe_1_1"), "split_fiber_count").unwrap()),
        Some(1)
    );
    assert_eq!(
        jbool(jget(find_cond(&ev_dec, "probe_1_1"), "goal_satisfied").unwrap()),
        Some(false)
    );
    assert_eq!(
        jnat(jget(find_cond(&ev_dec, "probe_1_2"), "split_fiber_count").unwrap()),
        Some(0)
    );
    assert_eq!(
        jbool(jget(find_cond(&ev_dec, "probe_1_2"), "goal_satisfied").unwrap()),
        Some(true)
    );

    // 3. repair (Prop 1.15): probe_1_1 has 1 split (disjoint repairs on {fault_a, fault_b});
    //    probe_1_2 (cost 3) has 0 splits ({normal, normal_alt} share common repair (0,0)) and wins!
    let (_env_rep, ev_rep) = run_goal("repair")?;
    let gc_rep = jget(jget(&ev_rep, "certificates").unwrap(), "goal_comparison").unwrap();
    assert_eq!(jstr(jget(gc_rep, "min_cost").unwrap()), Some("3"));
    assert_eq!(
        jnat(jget(find_cond(&ev_rep, "probe_1_1"), "split_fiber_count").unwrap()),
        Some(1)
    );
    assert_eq!(
        jnat(jget(find_cond(&ev_rep, "probe_1_2"), "split_fiber_count").unwrap()),
        Some(0)
    );

    // 4. identify: probe_1_1 has 2 splits ({normal, normal_alt} & {fault_a, fault_b}),
    //    probe_1_2 has 1 split ({normal, normal_alt}), probe_1_3_entry (cost 5) has 0 splits and wins!
    let (_env_id, ev_id) = run_goal("identify")?;
    let gc_id = jget(jget(&ev_id, "certificates").unwrap(), "goal_comparison").unwrap();
    assert_eq!(jstr(jget(gc_id, "min_cost").unwrap()), Some("5"));
    assert_eq!(
        jnat(jget(find_cond(&ev_id, "probe_1_1"), "split_fiber_count").unwrap()),
        Some(2)
    );
    assert_eq!(
        jnat(jget(find_cond(&ev_id, "probe_1_2"), "split_fiber_count").unwrap()),
        Some(1)
    );
    assert_eq!(
        jnat(jget(find_cond(&ev_id, "probe_1_3_entry"), "split_fiber_count").unwrap()),
        Some(0)
    );

    // 5. --check-fibers --goal on multi-subject snapshot + negative: --goal repair without --change -> exit 64
    let map_multi = r#"
archmap WithdrawM using WithdrawS {
  origin o0 observed via static_analysis @ "src/wallet.rs:1-5";
  snapshot s_multi by o0 {
    subject w_ok:  Wallet { fa = 0; fb = 0; entry_tag = 0; fix_a = 0; fix_b = 0; }
    subject w_fa:  Wallet { fa = 1; fb = 0; entry_tag = 0; fix_a = 0; fix_b = 0; }
    subject w_fb:  Wallet { fa = 0; fb = 1; entry_tag = 0; fix_a = 0; fix_b = 0; }
    subject w_ab:  Wallet { fa = 1; fb = 1; entry_tag = 0; fix_a = 0; fix_b = 0; }
  }
}
"#;
    ws.write("maps/m.archmap", map_multi)?;
    let cf_det = cli(
        &ws,
        &[
            "plan-obs",
            "--check-fibers",
            "--snapshot",
            "s_multi",
            "--expose",
            "probe_1_1",
            "--expose",
            "probe_1_2",
            "--target",
            "item_a_ok",
            "--target",
            "item_b_ok",
            "--goal",
            "detect",
            "--no-cache",
        ],
    );
    assert_eq!(
        cf_det.exit_code, 0,
        "stderr={} stdout={}",
        cf_det.stderr, cf_det.stdout
    );
    let cf_det_env = parse_env(&cf_det)?;
    let cf_det_ev = load_evidence(&ws, &cf_det_env);
    let cf_gc = jget(jget(&cf_det_ev, "certificates").unwrap(), "goal_comparison").unwrap();
    assert_eq!(jstr(jget(cf_gc, "min_cost").unwrap()), Some("2"));
    assert_eq!(
        jbool(jget(cf_gc, "bounded_sample_check").unwrap()),
        Some(true)
    );

    let bad_no_change = cli(
        &ws,
        &[
            "plan-obs",
            "--check-fibers",
            "--snapshot",
            "s_multi",
            "--expose",
            "probe_1_1",
            "--target",
            "item_a_ok",
            "--goal",
            "repair",
        ],
    );
    assert_eq!(
        bad_no_change.exit_code, 64,
        "expected exit 64 without --change"
    );
    Ok(())
}

/// AC4(2) B2 + AC5(1) B4: 1 手目観測 → `--from <handle> --observe` ファイバー絞り込み →
/// 2 手目 `(0, 1)` Gwei 選択 → 2 手目 `--observe` で共通最小編集復号 → `verify --on <handle>#0` 直結。
#[test]
fn ac4_2_and_ac5_1_b2_b4_observe_narrowing_second_move_and_common_repair_handle() -> TRes {
    let ws = TempWs::new("ac4_b2_b4_second_move")?;
    let schema = r#"
schema TwoStageS version 1 {
  entity Vault "two-stage fault state" {
    fa: Z "fault A";
    fb: Z "fault B";
    fix_a: Z "repair A";
    fix_b: Z "repair B";
    aux: Z "unrelated aux tag";
  }
}
"#;
    let law = r#"
law TwoStageL using TwoStageS {
  invariant required ok_a(v: Vault) { v.fa == v.fix_a }
  invariant required ok_b(v: Vault) { v.fb == v.fix_b }

  // 1 手目 (1, 1) Gwei: コスト 2
  view obs_1_1(v: Vault): Z observe_cost 2 = 1 * v.fa + 1 * v.fb;
  // 2 手目 (0, 1) Gwei: コスト 1（(1,1)=1 のファイバー {fault_a, fault_b} を最小費用 1 で分離）
  view obs_0_1(v: Vault): Z observe_cost 1 = 0 * v.fa + 1 * v.fb;
  // 高価な全観測: コスト 10
  view obs_full(v: Vault): Z observe_cost 10 = 10 * v.fa + 100 * v.fb + v.aux;

  change fix_vault(v: Vault) {
    allow v.fix_a = 0 cost 0;
    allow v.fix_a = 1 cost 1;
    allow v.fix_b = 0 cost 0;
    allow v.fix_b = 1 cost 1;
  }
}
"#;
    let map = r#"
archmap TwoStageM using TwoStageS {
  origin o0 observed via static_analysis @ "src/vault.rs:1-5";
  origin p proposed via llm_candidate note "fault branch";

  snapshot s0 by o0 {
    subject v0: Vault { fa = 0; fb = 0; fix_a = 0; fix_b = 0; aux = 0; }
  }
  snapshot s_fa by o0 {
    subject v0: Vault { fa = 1; fb = 0; fix_a = 0; fix_b = 0; aux = 0; }
  }

  interpretation hyp on s0 {
    branch ok_0      by p { v0.fa = 0; v0.fb = 0; v0.aux = 0; }
    branch fault_a_0 by p { v0.fa = 1; v0.fb = 0; v0.aux = 0; }
    branch fault_a_1 by p { v0.fa = 1; v0.fb = 0; v0.aux = 1; }
    branch fault_b_0 by p { v0.fa = 0; v0.fb = 1; v0.aux = 0; }
    branch fault_ab  by p { v0.fa = 1; v0.fb = 1; v0.aux = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // Round 1: initial adaptive plan for --goal repair
    let r1 = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "hyp",
            "--change",
            "TwoStageL.fix_vault",
            "--expose",
            "obs_1_1",
            "--expose",
            "obs_0_1",
            "--expose",
            "obs_full",
            "--goal",
            "repair",
            "--adaptive",
            "--no-cache",
        ],
    );
    assert_eq!(
        r1.exit_code, 0,
        "r1 stderr={} stdout={}",
        r1.stderr, r1.stdout
    );
    let env1 = parse_env(&r1)?;
    let h1 = env1.handle.clone().expect("handle h1");

    // Round 2: observe obs_1_1=1 via --from <h1> -> narrows to {fault_a_0, fault_a_1, fault_b_0},
    //          splits remain, and 2nd-move MUST select obs_0_1 (cost 1) over obs_full (cost 10)!
    let r2 = cli(
        &ws,
        &[
            "plan-obs",
            "--from",
            &h1,
            "--observe",
            "obs_1_1=1",
            "--no-cache",
        ],
    );
    assert_eq!(
        r2.exit_code, 0,
        "r2 stderr={} stdout={}",
        r2.stderr, r2.stdout
    );
    let env2 = parse_env(&r2)?;
    assert_eq!(env2.verdict, Verdict::Established);
    let h2 = env2.handle.clone().expect("handle h2");
    let ev2 = load_evidence(&ws, &env2);
    let of2 = jget(jget(&ev2, "certificates").unwrap(), "observed_fiber").unwrap();
    assert_eq!(jnat(jget(of2, "remaining_branch_count").unwrap()), Some(3));
    assert_eq!(jbool(jget(of2, "goal_decided").unwrap()), Some(false));
    let next_q = jstr(jget(of2, "recommended_next_query").unwrap()).unwrap();
    assert!(
        next_q.contains("obs_0_1"),
        "expected 2nd-move obs_0_1, got `{next_q}`"
    );

    // Round 3: observe obs_0_1=0 via --from <h2> -> narrows to {fault_a_0, fault_a_1}.
    //          Even though 2 branches remain (aux=0 vs aux=1), BOTH share common minimal repair fix_a=1, fix_b=0 (cost 1)!
    let r3 = cli(
        &ws,
        &[
            "plan-obs",
            "--from",
            &h2,
            "--observe",
            "obs_0_1=0",
            "--no-cache",
        ],
    );
    assert_eq!(
        r3.exit_code, 0,
        "r3 stderr={} stdout={}",
        r3.stderr, r3.stdout
    );
    let env3 = parse_env(&r3)?;
    assert_eq!(env3.verdict, Verdict::Established);
    let h3 = env3.handle.clone().expect("handle h3");
    let ev3 = load_evidence(&ws, &env3);
    let of3 = jget(jget(&ev3, "certificates").unwrap(), "observed_fiber").unwrap();
    assert_eq!(jnat(jget(of3, "remaining_branch_count").unwrap()), Some(2));
    assert_eq!(jbool(jget(of3, "goal_decided").unwrap()), Some(true));

    let repair_cand = env3
        .candidates
        .iter()
        .find(|c| c.kind == "common_minimal_repair")
        .expect("expected common_minimal_repair candidate");
    assert_eq!(repair_cand.cost.as_deref(), Some("1"));

    // AC5(1) B4: chain Round 3 handle h3 directly into `verify --on <h3>#0` on snapshot s_fa!
    let verify_on = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s_fa",
            "--on",
            &format!("{h3}#0"),
            "--no-cache",
        ],
    );
    assert_eq!(
        verify_on.exit_code, 0,
        "verify --on common_minimal_repair failed: stderr={} stdout={}",
        verify_on.stderr, verify_on.stdout
    );
    let ver_env = parse_env(&verify_on)?;
    assert_eq!(ver_env.verdict, Verdict::Established);

    // Negative: impossible observation -> EmptyInterpretationFiber (undetermined, exit 2)
    let r_empty = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "hyp",
            "--change",
            "TwoStageL.fix_vault",
            "--goal",
            "repair",
            "--observe",
            "obs_1_1=99",
            "--no-cache",
        ],
    );
    assert_eq!(r_empty.exit_code, 2, "expected exit 2 on empty fiber");
    let env_empty = parse_env(&r_empty)?;
    assert_eq!(env_empty.verdict, Verdict::Undetermined);
    assert!(
        env_empty
            .proof_scope
            .as_ref()
            .unwrap()
            .vacuously_true_empty_fiber
    );
    assert!(
        env_empty
            .findings
            .iter()
            .any(|f| f.code == "empty_interpretation_fiber")
    );

    // Negative: unknown slot in --observe -> exit 64
    let r_unknown = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "hyp",
            "--observe",
            "v0.nonexistent=1",
        ],
    );
    assert_eq!(
        r_unknown.exit_code, 64,
        "expected exit 64 for unknown observe slot"
    );
    Ok(())
}

/// AC4(2) B3: 81 候補（3^4）＋冗長クエリ（>16 本）時計問題での
/// 同値分割重複排除・定数クエリ枝刈り・到達不能層枝刈り・`--max-strata` 上限検査。
#[test]
fn ac4_2_b3_adaptive_81_candidates_clock_dedup_and_max_strata() -> TRes {
    let ws = TempWs::new("ac4_b3_clock81")?;
    let schema = r#"
schema ClockS version 1 {
  entity Clock "4-dial 3-state clock (3^4 = 81 candidates)" {
    d0: Z "dial 0 (0..2)";
    d1: Z "dial 1 (0..2)";
    d2: Z "dial 2 (0..2)";
    d3: Z "dial 3 (0..2)";
    fixed_c: Z "constant field";
    adj: Z "repair adjustment";
  }
}
"#;
    // 19 candidate views (> DEFAULT_MAX_OBS_INDICES = 16!):
    // - 4 distinct dials (cost 1 each)
    // - 12 redundant higher-cost alias views inducing the EXACT SAME partitions (cost 3, 5, 7)
    // - 3 constant non-splitting views
    let law = r#"
law ClockL using ClockS {
  invariant required clock_ok(c: Clock) { c.d0 + c.d1 + c.d2 + c.d3 == c.adj }

  view q_d0(c: Clock): Z observe_cost 1 = c.d0;
  view q_d1(c: Clock): Z observe_cost 1 = c.d1;
  view q_d2(c: Clock): Z observe_cost 1 = c.d2;
  view q_d3(c: Clock): Z observe_cost 1 = c.d3;

  view q_d0_alias1(c: Clock): Z observe_cost 3 = 2 * c.d0 + 1;
  view q_d0_alias2(c: Clock): Z observe_cost 5 = 3 * c.d0 + 7;
  view q_d0_alias3(c: Clock): Z observe_cost 7 = c.d0 + 10;
  view q_d1_alias1(c: Clock): Z observe_cost 3 = 2 * c.d1 + 1;
  view q_d1_alias2(c: Clock): Z observe_cost 5 = 3 * c.d1 + 7;
  view q_d1_alias3(c: Clock): Z observe_cost 7 = c.d1 + 10;
  view q_d2_alias1(c: Clock): Z observe_cost 3 = 2 * c.d2 + 1;
  view q_d2_alias2(c: Clock): Z observe_cost 5 = 3 * c.d2 + 7;
  view q_d2_alias3(c: Clock): Z observe_cost 7 = c.d2 + 10;
  view q_d3_alias1(c: Clock): Z observe_cost 3 = 2 * c.d3 + 1;
  view q_d3_alias2(c: Clock): Z observe_cost 5 = 3 * c.d3 + 7;
  view q_d3_alias3(c: Clock): Z observe_cost 7 = c.d3 + 10;

  view q_const_a(c: Clock): Z observe_cost 1 = c.fixed_c;
  view q_const_b(c: Clock): Z observe_cost 2 = c.fixed_c + 5;
  view q_const_c(c: Clock): Z observe_cost 4 = 2 * c.fixed_c;

  change tune(c: Clock) {
    allow c.adj = 0 cost 1;
    allow c.adj = 1 cost 1;
  }
}
"#;
    let mut branches = String::new();
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                for d in 0..3 {
                    branches.push_str(&format!(
                        "    branch b_{a}_{b}_{c}_{d} by p {{ c0.d0 = {a}; c0.d1 = {b}; c0.d2 = {c}; c0.d3 = {d}; }}\n"
                    ));
                }
            }
        }
    }
    let map = format!(
        r#"
archmap ClockM using ClockS {{
  origin o0 observed via static_analysis @ "src/clock.rs:1-5";
  origin p proposed via llm_candidate note "clock state";

  snapshot s0 by o0 {{
    subject c0: Clock {{ fixed_c = 42; adj = 0; }}
  }}

  interpretation clock81 on s0 {{
{branches}  }}
}}
"#
    );
    ws.setup_ws(schema, law, &map)?;

    // 1. Default limits: 81 candidates + 19 raw views (> 16!) MUST complete without ResourceLimitExceeded!
    let out = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "clock81",
            "--change",
            "ClockL.tune",
            "--adaptive",
            "--no-cache",
        ],
    );
    assert!(
        out.exit_code == 0 || out.exit_code == 1,
        "clock81 should not hit resource limit (got code {}): stderr={} stdout={}",
        out.exit_code,
        out.stderr,
        out.stdout
    );
    let env = parse_env(&out)?;
    assert_ne!(
        env.verdict,
        Verdict::Undetermined,
        "clock81 must not be undetermined: findings={:?}",
        env.findings
    );
    let ev = load_evidence(&ws, &env);
    let ad_sum = jget(jget(&ev, "certificates").unwrap(), "adaptive_summary").unwrap();
    assert_eq!(
        jbool(jget(ad_sum, "adaptive_tree_decidable").unwrap()),
        Some(true)
    );
    let raw_q = jnat(jget(ad_sum, "query_count").unwrap()).unwrap();
    let dedup_q = jnat(jget(ad_sum, "deduplicated_query_count").unwrap()).unwrap();
    assert!(raw_q >= 19, "expected >= 19 raw queries, got {raw_q}");
    assert_eq!(
        dedup_q, 4,
        "expected exactly 4 deduplicated queries, got {dedup_q}"
    );
    let WireJson::Arr(eq_groups) = jget(ad_sum, "equivalent_query_groups").unwrap() else {
        panic!("equivalent_query_groups must be array");
    };
    assert_eq!(
        eq_groups.len(),
        4,
        "expected 4 equivalence groups (one per dial)"
    );
    let WireJson::Arr(const_pruned) = jget(ad_sum, "pruned_constant_queries").unwrap() else {
        panic!("pruned_constant_queries must be array");
    };
    assert!(
        const_pruned.len() >= 3,
        "expected >= 3 constant queries pruned, got {}",
        const_pruned.len()
    );

    // 2. --max-strata 1: MUST respect user cap and fail-closed with ResourceLimitExceeded (exit 2)!
    let capped = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "clock81",
            "--change",
            "ClockL.tune",
            "--adaptive",
            "--max-strata",
            "1",
            "--no-cache",
        ],
    );
    assert_eq!(capped.exit_code, 2, "expected exit 2 with --max-strata 1");
    let env_cap = parse_env(&capped)?;
    assert_eq!(env_cap.verdict, Verdict::Undetermined);
    assert!(
        env_cap
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded"),
        "expected resource_limit_exceeded finding, got {:?}",
        env_cap.findings
    );
    Ok(())
}

/// AC5(2) B5: `plan-obs --from-trace --max-state-dim N --predict` によるホールドアウト予測（4 手〜6 手）と負例 fail-closed。
#[test]
fn ac5_2_b5_hankel_from_trace_holdout_predict() -> TRes {
    let ws = TempWs::new("ac5_b5_hankel_predict")?;
    let schema = r#"
schema FibS version 1 {
  entity Sys "2D linear recurrence state" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law FibL using FibS {
  operation tick(s: Sys) {
    s.x' = s.y;
    s.y' = s.x + s.y;
  }
}
"#;
    // Fibonacci recurrence: y(0)=1, y(1)=1, y(2)=2, y(3)=3 (length up to 2N-1 = 3 for N=2).
    // Holdout predictions: step 4 => 5, step 5 => 8, step 6 => 13!
    let map = r#"
archmap FibM using FibS {
  origin o0 observed via static_analysis @ "src/fib.rs:1-3";
  origin o_spec specification via human_adopted note "fib trace";
  snapshot s0 by o0 {
    subject f0: Sys { x = 1; y = 1; }
  }
  trace fib_trace on Sys observing Q by o_spec {
    [] => 1;
    [tick] => 1;
    [tick, tick] => 2;
    [tick, tick, tick] => 3;
  }
  trace short_trace on Sys observing Q by o_spec {
    [] => 1;
    [tick] => 1;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    let pred_out = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "fib_trace",
            "--max-state-dim",
            "2",
            "--predict",
            "tick.tick.tick.tick,tick->tick->tick->tick->tick,[tick,tick,tick,tick,tick,tick]",
            "--no-cache",
        ],
    );
    assert_eq!(
        pred_out.exit_code, 0,
        "predict stderr={} stdout={}",
        pred_out.stderr, pred_out.stdout
    );
    let env = parse_env(&pred_out)?;
    assert_eq!(env.verdict, Verdict::Established);
    let ev = load_evidence(&ws, &env);
    let hp = jget(jget(&ev, "certificates").unwrap(), "hankel_predictions")
        .expect("expected hankel_predictions cert");
    let WireJson::Arr(preds) = jget(hp, "predictions").unwrap() else {
        panic!("predictions not array");
    };
    assert_eq!(preds.len(), 3);
    assert_eq!(
        jstr(jget(&preds[0], "predicted_display").unwrap()),
        Some("5")
    );
    assert_eq!(
        jbool(jget(&preds[0], "observed_in_trace").unwrap()),
        Some(false)
    );
    assert_eq!(
        jstr(jget(&preds[1], "predicted_display").unwrap()),
        Some("8")
    );
    assert_eq!(
        jstr(jget(&preds[2], "predicted_display").unwrap()),
        Some("13")
    );
    assert_eq!(
        env.candidates
            .iter()
            .filter(|c| c.kind == "hankel_prediction")
            .count(),
        3
    );

    // Negative 1: unknown op in --predict -> exit 64
    let bad_op = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "fib_trace",
            "--max-state-dim",
            "2",
            "--predict",
            "unknown_op",
        ],
    );
    assert_eq!(
        bad_op.exit_code, 64,
        "expected exit 64 for unknown --predict op"
    );

    // Negative 2: --predict without --from-trace -> exit 64
    let bad_flag = cli(&ws, &["plan-obs", "--predict", "tick"]);
    assert_eq!(
        bad_flag.exit_code, 64,
        "expected exit 64 for --predict without --from-trace"
    );

    // Negative 3: trace shorter than 2N-1 -> fail-closed Undetermined (exit 2), NO fabricated predictions
    let short_out = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "short_trace",
            "--max-state-dim",
            "2",
            "--predict",
            "tick.tick.tick.tick",
            "--no-cache",
        ],
    );
    assert_eq!(
        short_out.exit_code, 2,
        "short trace (< 2N-1) must be undetermined, got code {}",
        short_out.exit_code
    );
    let short_env = parse_env(&short_out)?;
    assert_eq!(short_env.verdict, Verdict::Undetermined);
    assert!(
        !short_env
            .candidates
            .iter()
            .any(|c| c.kind == "hankel_prediction")
    );
    Ok(())
}

/// AC5(3) B6: `verify --all-words --op <OP>...` の操作部分集合フィルタと負例 exit 64。
#[test]
fn ac5_3_b6_verify_all_words_op_subset_filter() -> TRes {
    let ws = TempWs::new("ac5_b6_verify_op")?;
    let schema = r#"
schema OpFilterS version 1 {
  entity Pair "conservation pair" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law OpFilterL using OpFilterS {
  invariant required sum_ten(p: Pair) { p.x + p.y == 10 }

  operation transfer(p: Pair) {
    p.x' = p.x + 1;
    p.y' = p.y - 1;
  }

  operation mint_unsafe(p: Pair) {
    p.x' = p.x + 1;
    p.y' = p.y;
  }
}
"#;
    let map = r#"
archmap OpFilterM using OpFilterS {
  origin o0 observed via static_analysis @ "src/pair.rs:1-4";
  snapshot s0 by o0 {
    subject p0: Pair { x = 4; y = 6; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. Without --op: includes mint_unsafe -> Refuted (exit 1)
    let all_out = cli(&ws, &["verify", "--all-words", "--no-cache"]);
    assert_eq!(all_out.exit_code, 1, "expected Refuted across all ops");
    assert_eq!(parse_env(&all_out)?.verdict, Verdict::Refuted);

    // 2. With --op transfer: ONLY safe op -> Established (exit 0) without editing .law!
    let safe_out = cli(
        &ws,
        &["verify", "--all-words", "--op", "transfer", "--no-cache"],
    );
    assert_eq!(
        safe_out.exit_code, 0,
        "expected Established for --op transfer: stderr={} stdout={}",
        safe_out.stderr, safe_out.stdout
    );
    let safe_env = parse_env(&safe_out)?;
    assert_eq!(safe_env.verdict, Verdict::Established);

    // 3. With --op mint_unsafe: ONLY unsafe op -> Refuted (exit 1)
    let unsafe_out = cli(
        &ws,
        &["verify", "--all-words", "--op", "mint_unsafe", "--no-cache"],
    );
    assert_eq!(
        unsafe_out.exit_code, 1,
        "expected Refuted for --op mint_unsafe"
    );
    assert_eq!(parse_env(&unsafe_out)?.verdict, Verdict::Refuted);

    // 4. Negative: unknown op -> exit 64
    let unknown_op = cli(&ws, &["verify", "--all-words", "--op", "does_not_exist"]);
    assert_eq!(
        unknown_op.exit_code, 64,
        "expected exit 64 for unknown --op"
    );

    // 5. Negative: --op without --all-words -> exit 64
    let conflict = cli(&ws, &["verify", "--op", "transfer"]);
    assert_eq!(
        conflict.exit_code, 64,
        "expected exit 64 for --op without --all-words"
    );
    Ok(())
}

/// R1 監査回帰テスト:
/// - M3 + m3(2): `change` と `invariant` のパラメータ名が異なる複数主体 `--check-fibers --goal repair` 正例
/// - M4: `--interpretation --expose` での未知スロット・未知主体・ガード付き `expose` の fail-closed 拒否
/// - M5: `verify --snapshot <other> --on <handle>#0` のクロススナップショット型不一致拒否
/// - m3(1): `--from <plan-obs-handle> --observe` 前のファイル改変による stale handle 拒否 (exit 65)
/// - m3(3): `plan-obs --from-trace --predict` の反証 (`Refuted`) 時に予測が捏造されないこと
/// - m3(4) + m5: `verify --all-words --op` の別エンティティ操作拒否・`--law-module` 併用・順序正規化
#[test]
fn r1_audit_regressions_soundness_and_edge_cases() -> TRes {
    // 1. M3 + m3(2): change(w: Wallet) vs invariant(x: Wallet) with multiple subjects
    {
        let ws = TempWs::new("r1_m3_diff_param_check_fibers_repair")?;
        let schema = r#"
schema DiffParamS version 1 {
  entity Wallet "wallet" {
    fa: Z "fault";
    fix_a: Z "repair";
  }
}
"#;
        let law = r#"
law DiffParamL using DiffParamS {
  invariant required ok_a(x: Wallet) { x.fa == x.fix_a }
  view obs_fa(y: Wallet): Z observe_cost 1 = y.fa;
  change repair_w(w: Wallet) {
    allow w.fix_a = 0 cost 0;
    allow w.fix_a = 1 cost 1;
  }
}
"#;
        let map = r#"
archmap DiffParamM using DiffParamS {
  origin o0 observed via static_analysis @ "src/w.rs:1-4";
  snapshot s_multi by o0 {
    subject w_ok:  Wallet { fa = 0; fix_a = 0; }
    subject w_bad: Wallet { fa = 1; fix_a = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--check-fibers",
                "--snapshot",
                "s_multi",
                "--expose",
                "obs_fa",
                "--target",
                "ok_a",
                "--change",
                "DiffParamL.repair_w",
                "--goal",
                "repair",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "M3: different param names should establish repair goal: stderr={} stdout={}",
            out.stderr, out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    // 2. M4 + M5 + m3(1): unknown/guarded --expose, cross-snapshot type mismatch, stale --from handle
    {
        let ws = TempWs::new("r1_m4_m5_stale")?;
        let schema = r#"
schema GuardS version 1 {
  entity BoxA "box A" {
    f: Z "fault";
    r: Z "repair";
  }
  entity BoxB "box B (different type)" {
    other: Z "other field";
  }
}
"#;
        let law = r#"
law GuardL using GuardS {
  invariant required ok(a: BoxA) { a.f == a.r }
  view obs_f(a: BoxA): Z observe_cost 1 = a.f;
  expose guarded_ex(a: BoxA) when a.f == 1 { reads a.f; }
  change fix_a(a: BoxA) {
    allow a.r = 0 cost 0;
    allow a.r = 1 cost 1;
  }
}
"#;
        let map = r#"
archmap GuardM using GuardS {
  origin o0 observed via static_analysis @ "src/box.rs:1-4";
  origin p proposed via llm_candidate note "hyp";
  snapshot s0 by o0 {
    subject b0: BoxA { f = 0; r = 0; }
  }
  snapshot s_wrong by o0 {
    subject b0: BoxB { other = 7; }
  }
  interpretation hyp on s0 {
    branch ok  by p { b0.f = 0; }
    branch bad by p { b0.f = 1; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;

        // M4a: unknown subject/field in --expose -> exit 64
        let bad_subj = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--expose",
                "nonexistent.f",
            ],
        );
        assert_eq!(bad_subj.exit_code, 64, "M4: unknown subject must exit 64");

        let bad_field = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--expose",
                "b0.typo",
            ],
        );
        assert_eq!(bad_field.exit_code, 64, "M4: unknown field must exit 64");

        // M4b: guarded expose in --interpretation --goal -> Undetermined (exit 2)
        let guarded = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--expose",
                "guarded_ex",
                "--no-cache",
            ],
        );
        assert_eq!(
            guarded.exit_code, 2,
            "M4: guarded expose must fail-closed exit 2: stdout={}",
            guarded.stdout
        );
        assert_eq!(parse_env(&guarded)?.verdict, Verdict::Undetermined);

        // R2 M1: --observe on guarded expose MUST fail-closed with ApplicabilityConditionNotMet (exit 2), NOT false Established!
        let obs_guarded = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--observe",
                "guarded_ex=0",
                "--no-cache",
            ],
        );
        assert_eq!(
            obs_guarded.exit_code, 2,
            "R2 M1: --observe on guarded expose must exit 2: stdout={}",
            obs_guarded.stdout
        );
        assert_eq!(parse_env(&obs_guarded)?.verdict, Verdict::Undetermined);

        // R2 M2: goal_decided_now && !observations.is_empty() MUST NOT bypass --expose validation!
        let bypass_unknown = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--observe",
                "obs_f=1",
                "--expose",
                "nonexistent.f",
                "--no-cache",
            ],
        );
        assert_eq!(
            bypass_unknown.exit_code, 64,
            "R2 M2: invalid --expose with deciding --observe must exit 64: stdout={}",
            bypass_unknown.stdout
        );
        let bypass_guarded = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "detect",
                "--observe",
                "obs_f=1",
                "--expose",
                "guarded_ex",
                "--no-cache",
            ],
        );
        assert_eq!(
            bypass_guarded.exit_code, 2,
            "R2 M2: guarded --expose with deciding --observe must exit 2: stdout={}",
            bypass_guarded.stdout
        );

        // Produce common_minimal_repair handle on hyp after observing obs_f=1
        let rep = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--change",
                "GuardL.fix_a",
                "--goal",
                "repair",
                "--observe",
                "obs_f=1",
                "--no-cache",
            ],
        );
        assert_eq!(
            rep.exit_code, 0,
            "rep stderr={} stdout={}",
            rep.stderr, rep.stdout
        );
        let h_rep = parse_env(&rep)?.handle.expect("rep handle");

        // M5: verify --snapshot s_wrong --on <h_rep>#0 -> exit 64 (entity type mismatch)
        let mismatch = cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "s_wrong",
                "--on",
                &format!("{h_rep}#0"),
            ],
        );
        assert_eq!(
            mismatch.exit_code, 64,
            "M5: cross-snapshot type mismatch must exit 64: stdout={}",
            mismatch.stdout
        );

        // m3(1): mutate law -> --from <h_rep> --observe must fail with stale_handle (exit 65)
        let law_mut =
            format!("{law}\nlaw ExtraL using GuardS {{ view extra_v(a: BoxA): Z = a.f; }}\n");
        ws.write("laws/l.law", &law_mut)?;
        let stale = cli(&ws, &["plan-obs", "--from", &h_rep, "--observe", "obs_f=1"]);
        assert_eq!(
            stale.exit_code, 65,
            "m3(1): stale --from handle must exit 65: stdout={}",
            stale.stdout
        );
        assert!(stale.stdout.contains("stale_handle"));
    }

    // 2b. R2 M3: change(w: Wallet, flag: Bool) with scalar param on --check-fibers --goal repair
    //            MUST bind `w` properly and REFUTE a collapsed non-separating probe (no false Established!)
    {
        let ws = TempWs::new("r2_m3_scalar_param_change")?;
        let schema = r#"
schema ScalarChS version 1 {
  entity Wallet "wallet" {
    fa: Z "fault";
    fix_a: Z "repair";
  }
}
"#;
        let law = r#"
law ScalarChL using ScalarChS {
  invariant required ok_a(x: Wallet) { x.fa == x.fix_a }
  view const_probe(y: Wallet): Z observe_cost 1 = 0;
  view sep_probe(y: Wallet): Z observe_cost 2 = y.fa;
  change repair_w(w: Wallet, flag: Bool) {
    allow w.fix_a = if flag then 1 else 0 cost 1;
  }
}
"#;
        let map = r#"
archmap ScalarChM using ScalarChS {
  origin o0 observed via static_analysis @ "src/w.rs:1-4";
  snapshot s_multi by o0 {
    subject w_ok:  Wallet { fa = 0; fix_a = 0; }
    subject w_bad: Wallet { fa = 1; fix_a = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        // const_probe collapses w_ok (needs fix_a=0) and w_bad (needs fix_a=1) into 1 fiber -> MUST Refute (exit 1)!
        let refuted = cli(
            &ws,
            &[
                "plan-obs",
                "--check-fibers",
                "--snapshot",
                "s_multi",
                "--expose",
                "const_probe",
                "--target",
                "ok_a",
                "--change",
                "ScalarChL.repair_w",
                "--goal",
                "repair",
                "--no-cache",
            ],
        );
        assert_eq!(
            refuted.exit_code, 1,
            "R2 M3: collapsed fiber with scalar-param change must Refute (exit 1), not false Established: stdout={}",
            refuted.stdout
        );
        assert_eq!(parse_env(&refuted)?.verdict, Verdict::Refuted);

        // sep_probe separates w_ok and w_bad -> MUST Establish (exit 0)!
        let est = cli(
            &ws,
            &[
                "plan-obs",
                "--check-fibers",
                "--snapshot",
                "s_multi",
                "--expose",
                "sep_probe",
                "--target",
                "ok_a",
                "--change",
                "ScalarChL.repair_w",
                "--goal",
                "repair",
                "--no-cache",
            ],
        );
        assert_eq!(
            est.exit_code, 0,
            "R2 M3: separating probe with scalar-param change must Establish: stdout={}",
            est.stdout
        );
        assert_eq!(parse_env(&est)?.verdict, Verdict::Established);

        // R3 M1 + m3: scalar unary view/expose on --check-fibers --goal MUST exit 64 (no type confusion!)
        let law_scalar_obs = format!(
            "{law}\nlaw ScalarObsL using ScalarChS {{\n  view bogus_scalar_v(n: Z): Z = 0;\n  expose bogus_scalar_ex(n: Z) {{ reads 0; }}\n}}\n"
        );
        ws.write("laws/l.law", &law_scalar_obs)?;
        for bad_obs in ["bogus_scalar_v", "bogus_scalar_ex"] {
            let out = cli(
                &ws,
                &[
                    "plan-obs",
                    "--check-fibers",
                    "--snapshot",
                    "s_multi",
                    "--expose",
                    bad_obs,
                    "--target",
                    "ok_a",
                    "--goal",
                    "detect",
                ],
            );
            assert_eq!(
                out.exit_code, 64,
                "R3 M1: scalar unary observer `{bad_obs}` must exit 64, got: {}",
                out.stdout
            );
            assert!(
                out.stdout.contains("invalid_observer_arity"),
                "expected invalid_observer_arity for `{bad_obs}`, got: {}",
                out.stdout
            );
        }
    }

    // 3. m3(3): Refuted Hankel trace with --predict must NOT emit hankel_predictions
    {
        let ws = TempWs::new("r1_m3_refuted_hankel_predict")?;
        let schema = r#"
schema BadTraceS version 1 {
  entity S "s" { v: Q "v"; }
}
"#;
        let law = r#"
law BadTraceL using BadTraceS {
  operation tick(s: S) { s.v' = s.v; }
  view out(s: S): Q = s.v;
}
"#;
        // 1D linear system cannot produce 1, 2, 5 (ratio 2 then 2.5 -> rank > 1 -> Refuted!)
        let map = r#"
archmap BadTraceM using BadTraceS {
  origin o0 observed via static_analysis @ "src/t.rs:1-3";
  snapshot s0 by o0 { subject x: S { v = 1; } }
  trace bad_tr on S observing Q by o0 {
    [] => 1;
    [tick] => 2;
    [tick, tick] => 5;
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--from-trace",
                "bad_tr",
                "--max-state-dim",
                "1",
                "--predict",
                "tick.tick.tick",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 1,
            "expected Refuted (exit 1): stdout={}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Refuted);
        assert!(
            !env.candidates.iter().any(|c| c.kind == "hankel_prediction"),
            "refuted trace must not fabricate hankel_prediction candidates"
        );
        let ev = load_evidence(&ws, &env);
        assert!(
            jget(jget(&ev, "certificates").unwrap(), "hankel_predictions").is_none(),
            "refuted trace must not emit hankel_predictions certificate"
        );
    }

    // 4. m3(4) + m5: verify --all-words --op rejects wrong entity, works with --law-module, order-independent
    {
        let ws = TempWs::new("r1_m3_m5_op_filter")?;
        let schema = r#"
schema MultiEntS version 1 {
  entity A "entity A" { x: Q "x"; y: Q "y"; }
  entity B "entity B" { z: Q "z"; }
}
"#;
        let law = r#"
law ModA using MultiEntS {
  invariant required sum_a(a: A) { a.x + a.y == 10 }
  operation op_safe_1(a: A) { a.x' = a.x + 1; a.y' = a.y - 1; }
  operation op_safe_2(a: A) { a.x' = a.x - 1; a.y' = a.y + 1; }
  operation op_other_entity(b: B) { b.z' = b.z + 1; }
}
"#;
        let map = r#"
archmap MultiEntM using MultiEntS {
  origin o0 observed via static_analysis @ "src/m.rs:1-4";
  snapshot s0 by o0 {
    subject a0: A { x = 4; y = 6; }
    subject b0: B { z = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;

        // Wrong-entity op rejected with exit 64
        let wrong_ent = cli(
            &ws,
            &[
                "verify",
                "--all-words",
                "--entity",
                "A",
                "--law-module",
                "ModA",
                "--target",
                "ModA.sum_a",
                "--op",
                "op_other_entity",
            ],
        );
        assert_eq!(
            wrong_ent.exit_code, 64,
            "m3(4): op targeting wrong entity must exit 64: stdout={}",
            wrong_ent.stdout
        );
        assert!(
            wrong_ent.stdout.contains("invalid_operation"),
            "expected invalid_operation, got {}",
            wrong_ent.stdout
        );

        // Order-independent --op with --law-module
        let ab = cli(
            &ws,
            &[
                "verify",
                "--all-words",
                "--entity",
                "A",
                "--law-module",
                "ModA",
                "--target",
                "ModA.sum_a",
                "--op",
                "op_safe_1",
                "--op",
                "op_safe_2",
                "--no-cache",
            ],
        );
        let ba = cli(
            &ws,
            &[
                "verify",
                "--all-words",
                "--entity",
                "A",
                "--law-module",
                "ModA",
                "--target",
                "ModA.sum_a",
                "--op",
                "op_safe_2",
                "--op",
                "op_safe_1",
                "--no-cache",
            ],
        );
        assert_eq!(ab.exit_code, 0, "ab stdout={}", ab.stdout);
        assert_eq!(ba.exit_code, 0, "ba stdout={}", ba.stdout);
        let env_ab = parse_env(&ab)?;
        let env_ba = parse_env(&ba)?;
        assert_eq!(env_ab.verdict, Verdict::Established);
        assert_eq!(env_ba.verdict, Verdict::Established);
        assert_eq!(
            env_ab.handle, env_ba.handle,
            "m5: --op order must produce identical deterministic handle"
        );
    }

    Ok(())
}

#[test]
fn issues_8558_8559_8560_regressions() -> TRes {
    // #8558: unused Q field consistency, --goal repair Z linear fallback, --coverage ViewCall + 2-field pair
    {
        let ws = TempWs::new("iss8558_plan_obs")?;
        let schema = r#"
schema S58 version 1 {
  data Mode "m" { Fast "f"; Safe "s"; }
  entity Cfg "c" {
    a: Z "a";
    b: Z "b";
    unused_q: Q "uq";
    mode: Mode "mode";
  }
}
"#;
        let law = r#"
law L58 using S58 {
  view is_fast(c: Cfg): Bool = c.mode == Fast;
  invariant required eq_ab(c: Cfg) { c.a - c.b == 0 }
  invariant required mode_ok(c: Cfg) { is_fast(c) or c.mode == Safe }
  change fix_a(c: Cfg, d: Z) { allow c.a = c.a + d; }
  expose pub(c: Cfg) { reads c.mode; }
}
"#;
        let map = r#"
archmap M58 using S58 {
  origin o1 specification via human_adopted note "base";
  origin p1 proposed via llm_candidate note "hyp";
  snapshot v0 by o1 {
    subject c1: Cfg { a = 5; b = 5; unused_q = 1/2; mode = Fast; }
  }
  interpretation hyp on v0 {
    branch h1 by p1 { c1.a = 5; c1.b = 5; }
    branch h2 by p1 { c1.a = 3; c1.b = 5; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let p_default = parse_env(&cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
            ],
        ))?;
        let p_decide = parse_env(&cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
                "--goal",
                "decide",
            ],
        ))?;
        assert_eq!(
            p_default.verdict, p_decide.verdict,
            "#8558 unused Q field must not cause --goal default vs decide mismatch"
        );

        let p_rep = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
                "--goal",
                "repair",
                "--change",
                "L58.fix_a",
            ],
        );
        assert_eq!(
            p_rep.exit_code, 0,
            "#8558 --goal repair on 1-var Z linear allow must succeed: {}",
            p_rep.stdout
        );

        let cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v0",
                "--expose",
                "L58.pub",
            ],
        );
        assert_eq!(
            cov.exit_code, 1,
            "#8558 --coverage with unexposed 2-var eq_ab must return exit 1 (refuted): {}",
            cov.stdout
        );
        assert!(
            cov.stdout.contains("coverage_recommendation"),
            "#8558 2-var coupled invariant must emit 2-field pair recommendation: {}",
            cov.stdout
        );
    }

    // #8559: branching DAG + after, 20-layer diamond DAG, Bool/enum phase when, multi-entity verify --all-words exit 2
    {
        let ws = TempWs::new("iss8559_migrate_allwords")?;
        let schema = r#"
schema S59 version 1 {
  data Stage "st" { Init "i"; Done "d"; }
  entity Node "n" {
    flag: Bool "flag";
    st: Stage "st";
    x: Z "x";
  }
  entity Peer "p" {
    y: Z "y";
  }
}
"#;
        let mut diamond = String::from(
            r#"
law L59 using S59 {
  invariant required multi_ok(n: Node, p: Peer) { n.x + p.y >= 0 }
  operation inc(n: Node) { n.x' = n.x + 1; }
  operation do_flip(n: Node) {
    n.flag' = true;
    n.st' = Done;
  }
  migration m_bool(n: Node) {
    phase p0 when n.flag == false and n.st == Init;
    phase p1 when n.flag == true and n.st == Done;
    step flip from p0 to p1 via do_flip changes [n.flag, n.st];
  }
  migration m_branch_after(n: Node) {
    phase p0;
    phase p1;
    phase p2;
    phase p3;
    step s1 from p0 to p1 changes [n.x] cost 1;
    step s2 from p0 to p2 changes [n.x] cost 2;
    step s3 from p1 to p3 changes [n.x] cost 1 after s1;
    step s4 from p2 to p3 changes [n.x] cost 1 after s2;
  }
  migration m_diamond20(n: Node) {
"#,
        );
        diamond.push_str("    phase l0;\n");
        for i in 1..=20 {
            diamond.push_str(&format!(
                "    phase a{i};\n    phase b{i};\n    phase l{i};\n"
            ));
        }
        for i in 1..=20 {
            let prev = format!("l{}", i - 1);
            diamond.push_str(&format!(
                "    step sa{i} from {prev} to a{i} changes [n.x] cost 1;\n    step sb{i} from {prev} to b{i} changes [n.x] cost 2;\n    step ja{i} from a{i} to l{i} changes [n.x] cost 1;\n    step jb{i} from b{i} to l{i} changes [n.x] cost 1;\n"
            ));
        }
        diamond.push_str("  }\n}\n");

        let map = r#"
archmap M59 using S59 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject n1: Node { flag = false; st = Init; x = 1; }
    subject p1: Peer { y = 1; }
  }
}
"#;
        ws.setup_ws(schema, &diamond, map)?;
        let mb = cli(
            &ws,
            &["compose", "--migrate", "L59.m_bool", "--max-steps", "2"],
        );
        assert_eq!(mb.exit_code, 0, "#8559 Bool/enum migrate: {}", mb.stdout);

        let mba = cli(
            &ws,
            &[
                "compose",
                "--migrate",
                "L59.m_branch_after",
                "--max-steps",
                "3",
            ],
        );
        assert_eq!(
            mba.exit_code, 0,
            "#8559 branching DAG + after migrate: {}",
            mba.stdout
        );

        let md = cli(
            &ws,
            &[
                "compose",
                "--migrate",
                "L59.m_diamond20",
                "--from-phase",
                "l0",
                "--to-phase",
                "l20",
                "--max-steps",
                "40",
            ],
        );
        assert_eq!(
            md.exit_code, 0,
            "#8559 20-layer diamond DAG must succeed within bag budget: {}",
            md.stdout
        );

        let aw = cli(
            &ws,
            &[
                "verify",
                "--all-words",
                "--law-module",
                "L59",
                "--entity",
                "Node",
            ],
        );
        assert_eq!(
            aw.exit_code, 2,
            "#8559 multi-entity verify --all-words must exit 2 (not 64): {}",
            aw.stdout
        );
        assert!(
            aw.stdout.contains("tla export"),
            "#8559 multi-entity verify --all-words must recommend tla export: {}",
            aw.stdout
        );
    }

    // #8560: diff --on Fp isolation, Q discrete multi-allow, Set<FiniteEnum>, 2-hop Ref<E>, --assemble --join validation
    {
        let ws = TempWs::new("iss8560_misc")?;
        let schema = r#"
schema S60 version 1 {
  data Perm "p" { Read "r"; Write "w"; }
  entity Leaf "l" { lim: Q "lim"; }
  entity Mid "m" { leaf: Ref<Leaf> "leaf"; }
  entity Root "r" {
    mid: Ref<Mid> "mid";
    val: Q "val";
    perms: Set<Perm> "perms";
  }
  entity TagFp "tf" { tag: Fp(7) "tag"; }
}
"#;
        let law = r#"
law L60 using S60 {
  invariant required root_ok(r: Root) { r.val == r.mid.leaf.lim }
  invariant required has_read(r: Root) { Read in r.perms }
  change fix_val(r: Root, d: Q) { allow r.val = r.val + d; }
  change pick_val(r: Root) {
    allow r.val = 1 cost 1;
    allow r.val = 10 cost 2;
  }
  change fix_perms(r: Root, ps: Set<Perm>) { allow r.perms = ps; }
}
"#;
        let map = r#"
archmap M60 using S60 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject l1: Leaf { lim = 10; }
    subject m1: Mid { leaf = @v0/l1; }
    subject r1: Root { mid = @v0/m1; val = 1; perms = { Write }; }
    subject tf1: TagFp { tag = 3 mod 7; }
  }
  snapshot v1 by o1 {
    subject l1: Leaf { lim = 10; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;

        // 2-hop Ref<E> in solve + diff --on ignoring unrelated Fp(7) entity
        let s2hop = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.fix_val",
                "--target",
                "L60.root_ok",
            ],
        ))?;
        assert_eq!(s2hop.exit_code, 0, "#8560 2-hop Ref<E> solve: {s2hop:?}");
        let h2hop = s2hop.handle.expect("2-hop handle");
        let df = cli(
            &ws,
            &[
                "diff",
                "v0",
                "--on",
                &format!("{h2hop}#0"),
                "--target",
                "L60.root_ok",
            ],
        );
        assert_eq!(
            df.exit_code, 0,
            "#8560 diff --on must ignore unrelated Fp(7) entity: {}",
            df.stdout
        );

        // Also exercise diff --on WITHOUT --target to cover diff/revision.rs Fp entity-type filter
        let df_all = cli(&ws, &["diff", "v0", "--on", &format!("{h2hop}#0")]);
        assert_eq!(
            df_all.exit_code, 1,
            "#8560 diff --on (no --target) must evaluate without unsupported_coeff_ring: {}",
            df_all.stdout
        );
        assert!(
            !df_all.stdout.contains("unsupported_coeff_ring")
                && df_all.stdout.contains("invariant_fixed"),
            "stdout={}",
            df_all.stdout
        );

        // Q discrete multi-allow solve --optimize
        let qopt = cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.pick_val",
                "--target",
                "L60.root_ok",
                "--optimize",
                "cost",
            ],
        );
        assert_eq!(
            qopt.exit_code, 0,
            "#8560 Q discrete multi-allow --optimize must succeed: {}",
            qopt.stdout
        );

        // Set<FiniteEnum> finite_repair solve
        let sset = cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.fix_perms",
                "--target",
                "L60.has_read",
            ],
        );
        assert_eq!(
            sset.exit_code, 0,
            "#8560 Set<FiniteEnum> solve must succeed: {}",
            sset.stdout
        );

        // compose --assemble --join rejects undefined entity/field with exit 65
        let bad_ent = cli(
            &ws,
            &[
                "compose",
                "--assemble",
                "--snapshots",
                "v0,v1",
                "--join",
                "NoSuchEnt.id==Leaf.lim",
            ],
        );
        assert_eq!(
            bad_ent.exit_code, 65,
            "#8560 unknown --join entity must exit 65: {}",
            bad_ent.stdout
        );
        let bad_fld = cli(
            &ws,
            &[
                "compose",
                "--assemble",
                "--snapshots",
                "v0,v1",
                "--join",
                "Leaf.no_such_field==Leaf.lim",
            ],
        );
        assert_eq!(
            bad_fld.exit_code, 65,
            "#8560 unknown --join field must exit 65: {}",
            bad_fld.stdout
        );
    }

    // R1 review counterexample regressions (Major 1, Major 2, Major 4)
    {
        // R1 Major 1: Q inequality --optimize scope,cost returns 2D non-dominated Pareto front
        let ws = TempWs::new("r1_m1_q_pareto_2d")?;
        let schema = r#"
schema R1S1 version 1 {
  entity P "p" { a: Q "a"; b: Q "b"; c: Q "c"; }
}
"#;
        let law = r#"
law R1L1 using R1S1 {
  invariant required ge1(p: P) { p.a + p.b >= 10 }
  invariant required ge2(p: P) { p.a + p.c >= 10 }
  change ch(p: P, da: Q, db: Q, dc: Q) {
    allow p.a = p.a + da cost 10;
    allow p.b = p.b + db cost 1;
    allow p.c = p.c + dc cost 2;
  }
}
"#;
        let map = r#"
archmap R1M1 using R1S1 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject p1: P { a = 0; b = 0; c = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let pareto2d = cli(
            &ws,
            &["solve", "--change", "R1L1.ch", "--optimize", "scope,cost"],
        );
        assert_eq!(pareto2d.exit_code, 0, "pareto2d={}", pareto2d.stdout);
        assert!(
            pareto2d.stdout.contains("\"scope_size\":1")
                && pareto2d.stdout.contains("\"scope_cost\":\"3\""),
            "R1 Major 1: --optimize scope,cost must keep both (size=1,cost=10) and (size=2,cost=3): {}",
            pareto2d.stdout
        );

        // R1 Major 2: branching DAG with cross-branch `after` (p2->p3 after s1) must NOT accept [s2, s3]
        let ws2 = TempWs::new("r1_m2_cross_branch_after")?;
        let sch2 = "schema R1S2 version 1 {\n  entity N \"n\" { x: Z \"x\"; }\n}\n";
        let law2 = r#"
law R1L2 using R1S2 {
  migration m_cross(n: N) {
    phase p0;
    phase p1;
    phase p2;
    phase p3;
    step s1 from p0 to p1 changes [n.x] cost 1;
    step s2 from p0 to p2 changes [n.x] cost 1;
    step s3 from p2 to p3 changes [n.x] cost 1 after s1;
  }
}
"#;
        let map2 = "archmap R1M2 using R1S2 {\n  origin o1 specification via human_adopted note \"seed\";\n  snapshot v0 by o1 { subject n1: N { x = 0; } }\n}\n";
        ws2.setup_ws(sch2, law2, map2)?;
        let mig = cli(
            &ws2,
            &["compose", "--migrate", "R1L2.m_cross", "--max-steps", "2"],
        );
        assert_ne!(
            mig.exit_code, 0,
            "R1 Major 2: cross-branch after (s3 after s1 with only 2 steps) must NOT be Established: {}",
            mig.stdout
        );

        // R2 Major 1: 2-var Z equality (kernel_dim=1) across 2 interpretation branches under --goal repair must fail-closed (exit 2)
        let ws3 = TempWs::new("r2_m1_linear_freedom_goal_repair")?;
        let sch3 = "schema R2S1 version 1 {\n  entity Cfg \"c\" { a: Z \"a\"; b: Z \"b\"; }\n}\n";
        let law3 = r#"
law R2L1 using R2S1 {
  invariant required sum10(c: Cfg) { c.a + c.b == 10 }
  change fix_ab(c: Cfg, da: Z, db: Z) {
    allow c.a = c.a + da;
    allow c.b = c.b + db;
  }
}
"#;
        let map3 = r#"
archmap R2M1 using R2S1 {
  origin o1 specification via human_adopted note "seed";
  origin p1 proposed via llm_candidate note "hyp";
  snapshot v0 by o1 { subject c1: Cfg { a = 0; b = 0; } }
  interpretation hyp on v0 {
    branch b1 by p1 { c1.a = 1; c1.b = 0; }
    branch b2 by p1 { c1.a = 2; c1.b = 0; }
  }
}
"#;
        ws3.setup_ws(sch3, law3, map3)?;
        let gr_free = cli(
            &ws3,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "repair",
                "--change",
                "R2L1.fix_ab",
            ],
        );
        assert_eq!(
            gr_free.exit_code, 2,
            "R2 Major 1: free-parameter multi-branch Z --goal repair must fail-closed (exit 2): {}",
            gr_free.stdout
        );

        // R2 Major 2: same-type 2 subjects (p1, p2) under Q inequality --optimize & --from pareto#0 must honor per-subject freeze_slots
        let ws4 = TempWs::new("r2_m2_same_type_two_subjects_freeze")?;
        let sch4 = "schema R2S2 version 1 {\n  entity Box \"b\" { x: Q \"x\"; }\n}\n";
        let law4 = r#"
law R2L2 using R2S2 {
  invariant required pos(b: Box) { b.x >= 5 }
  change fix_x(b: Box, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
        let map4 = r#"
archmap R2M2 using R2S2 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject b1: Box { x = 0; }
    subject b2: Box { x = 10; }
  }
}
"#;
        ws4.setup_ws(sch4, law4, map4)?;
        let opt2 = parse_env(&cli(
            &ws4,
            &["solve", "--change", "R2L2.fix_x", "--optimize", "scope"],
        ))?;
        assert_eq!(opt2.exit_code, 0, "opt2={opt2:?}");
        let h_opt2 = opt2.handle.expect("opt2 handle");
        // Optimal scope must be ONLY b1.x (size=1), NOT touching b2.x
        let synth2 = cli(&ws4, &["solve", "--from", &format!("{h_opt2}#0")]);
        assert_eq!(synth2.exit_code, 0, "synth2={}", synth2.stdout);
        assert!(
            synth2.stdout.contains("\"subject\":\"b1\"")
                && !synth2.stdout.contains("\"subject\":\"b2\""),
            "R2 Major 2: --from pareto#0 must freeze b2.x and only mutate b1.x: {}",
            synth2.stdout
        );
    }

    Ok(())
}

#[test]
fn issue_8576_goal_pre_state_warning_and_negative_controls() -> TRes {
    let ws = TempWs::new("iss8576_goal_pre_state")?;
    ws.write("src/cfg.py", "X = 200\nCAP = 100\n")?;
    let schema = r#"
schema S76 version 1 {
  entity Cfg "config" {
    x: Q "target metric";
    cap: Q "fixed capacity";
  }
}
"#;
    let law = r#"
law L76 using S76 {
  invariant required ok(c: Cfg) { c.x >= 0 }

  change bad_pre_goal(c: Cfg, dx: Q) {
    allow c.x = c.x + dx;
    goal c.x >= 350;
  }

  change good_post_goal(c: Cfg, dx: Q) {
    allow c.x = c.x + dx;
    goal c.x' >= 350;
  }

  change relative_pre_and_post_contradiction(c: Cfg, dx: Q) {
    allow c.x = c.x + dx;
    goal c.x' >= c.x + 10;
    goal c.x' <= c.x - 10;
  }

  change fixed_field_goal_contradiction(c: Cfg, dx: Q) {
    fix c.cap;
    allow c.x = c.x + dx;
    goal c.cap >= 500;
  }

  change satisfied_pre_goal_with_other_contradiction(c: Cfg, dx: Q) {
    allow c.x = c.x + dx;
    goal c.x >= 100;
    goal c.x' >= 500;
    goal c.x' <= 100;
  }
}
"#;
    let map = r#"
archmap M76 using S76 {
  origin sa observed via static_analysis @ "src/cfg.py:1-2";
  snapshot v1 by sa {
    subject c0: Cfg by sa @ "src/cfg.py:1-2" {
      x = 200;
      cap = 100;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 正例: goal c.x >= 350 (プライムなし事前状態参照で不成立) -> exit 1 + 構造化警告 + c.x' ヒント
    let bad_out = cli(
        &ws,
        &["solve", "--change", "L76.bad_pre_goal", "--snapshot", "v1"],
    );
    let bad_env = parse_env(&bad_out)?;
    assert_eq!(bad_env.exit_code, 1);
    assert_eq!(bad_env.verdict, Verdict::Refuted);
    let warn = bad_env
        .findings
        .iter()
        .find(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)
        })
        .expect("#8576 must emit goal_references_pre_state_of_allowed_slot warning");
    let detail = warn.detail.as_obj("warn.detail")?;
    assert_eq!(
        detail.get("clause_kind").and_then(|v| v.as_str("k").ok()),
        Some("goal")
    );
    let slots: Vec<&str> = detail
        .get("slots")
        .and_then(|v| v.as_arr("slots").ok())
        .expect("slots")
        .iter()
        .filter_map(|v| v.as_str("slot").ok())
        .collect();
    assert!(
        slots.contains(&"c.x"),
        "slots should include c.x: {slots:?}"
    );
    let primed: Vec<&str> = detail
        .get("suggested_primed_slots")
        .and_then(|v| v.as_arr("suggested_primed_slots").ok())
        .expect("suggested_primed_slots")
        .iter()
        .filter_map(|v| v.as_str("p").ok())
        .collect();
    assert!(
        primed.contains(&"c.x'"),
        "suggested_primed_slots should include c.x': {primed:?}"
    );

    // -H 人間向け出力でも c.x' ヒントが表示されること
    let bad_human = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76.bad_pre_goal",
            "--snapshot",
            "v1",
            "-H",
        ],
    );
    assert_eq!(bad_human.exit_code, 1);
    assert!(
        bad_human.stdout.contains("c.x'")
            && bad_human
                .stdout
                .contains("goal_references_pre_state_of_allowed_slot"),
        "-H output must display c.x' hint:\n{}",
        bad_human.stdout
    );

    // 2. 負例 A: プライム付き goal c.x' >= 350 -> exit 0, 警告なし
    let good_env = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76.good_post_goal",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(good_env.exit_code, 0);
    assert_eq!(good_env.verdict, Verdict::Established);
    assert!(
        !good_env.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "primed goal must not emit pre-state warning"
    );

    // 3. 負例 B: c.x' >= c.x + 10 のような事前・事後両参照の矛盾 -> 誤警告なし
    let rel_env = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76.relative_pre_and_post_contradiction",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(rel_env.exit_code, 1);
    assert_eq!(rel_env.verdict, Verdict::Refuted);
    assert!(
        !rel_env.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "relative pre+post comparison must not emit pre-state warning: {:?}",
        rel_env.findings
    );

    // 4. 負例 C: fix された非 allow フィールド参照 -> 誤警告なし
    let fixed_env = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76.fixed_field_goal_contradiction",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(fixed_env.exit_code, 1);
    assert_eq!(fixed_env.verdict, Verdict::Refuted);
    assert!(
        !fixed_env.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "fixed non-allowed field must not emit pre-state warning: {:?}",
        fixed_env.findings
    );

    // 5. 負例 D: 既に成立している事前状態 goal (200 >= 100) + 別制約の矛盾 -> 誤警告なし
    let sat_env = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76.satisfied_pre_goal_with_other_contradiction",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(sat_env.exit_code, 1);
    assert_eq!(sat_env.verdict, Verdict::Refuted);
    assert!(
        !sat_env.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "satisfied pre-state goal must not emit false warning: {:?}",
        sat_env.findings
    );

    Ok(())
}

#[test]
fn issue_8576_fp5_mixed_conjunction_and_finite_repair_edges() -> TRes {
    let ws = TempWs::new("iss8576_edges")?;
    ws.write("src/cfg.py", "X = 2\nY = 10\nFLAG = False\n")?;
    let schema = r#"
schema S76E version 1 {
  entity Cfg "config" {
    x: Fp(5) "mod 5 field";
    y: Q "scalar field";
    flag: Bool "bool field";
  }
}
"#;
    let law = r#"
law L76E using S76E {
  invariant required ok_q(c: Cfg) { c.y >= 0 }
  invariant required ok_fp(c: Cfg) { c.x == c.x }

  // Fp(5): 7 mod 5 == 2 mod 5 は事前状態で既に成立しているので、別の矛盾で Refuted になっても誤警告しないこと
  change fp5_satisfied_pre_goal(c: Cfg, d: Fp(5)) {
    allow c.x = c.x + d;
    goal c.x == 7 mod 5;
    goal c.x' == 1 mod 5;
    goal c.x' == 2 mod 5;
  }

  // Fp(5): 3 mod 5 != 2 mod 5 は事前状態で不成立なので、警告を発すること
  change fp5_contradicted_pre_goal(c: Cfg, d: Fp(5)) {
    allow c.x = c.x + d;
    goal c.x == 3 mod 5;
  }

  // 混在連言: 事前状態 conjunct `c.y >= 5` は既に成立しており、後ろの事後矛盾のみが不成立 -> 誤警告しないこと
  change mixed_conj_satisfied_pre(c: Cfg, dy: Q) {
    allow c.y = c.y + dy;
    goal c.y >= 5 and c.y' >= 500;
    goal c.y' <= 100;
  }

  // 混在連言: 事前状態 conjunct `c.y >= 500` が不成立 -> 警告を発すること
  change mixed_conj_contradicted_pre(c: Cfg, dy: Q) {
    allow c.y = c.y + dy;
    goal c.y >= 500 and c.y' >= 10;
  }

  // 有限修復 (Bool): 事前状態 c.flag == true が不成立 -> 警告を発すること
  change finite_bool_pre_goal(c: Cfg, f: Bool) {
    allow c.flag = f;
    goal c.flag == true;
  }
}
"#;
    let map = r#"
archmap M76E using S76E {
  origin sa observed via static_analysis @ "src/cfg.py:1-3";
  snapshot v1 by sa {
    subject c0: Cfg by sa @ "src/cfg.py:1-3" {
      x = 2 mod 5;
      y = 10;
      flag = false;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. Fp(5) 既成立 (2 == 7 mod 5) -> 誤警告なし
    let fp_sat = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76E.fp5_satisfied_pre_goal",
            "--snapshot",
            "v1",
            "--target",
            "L76E.ok_fp",
        ],
    ))?;
    assert_eq!(fp_sat.exit_code, 1, "expected refuted: {fp_sat:?}");
    assert!(
        !fp_sat.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "Fp(5) satisfied modular equality 2 == 7 (mod 5) must not emit false warning: {:?}",
        fp_sat.findings
    );

    // 2. Fp(5) 不成立 (2 == 3 mod 5) -> 警告あり
    let fp_bad = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76E.fp5_contradicted_pre_goal",
            "--snapshot",
            "v1",
            "--target",
            "L76E.ok_fp",
        ],
    ))?;
    assert_eq!(fp_bad.exit_code, 1, "expected refuted: {fp_bad:?}");
    assert!(
        fp_bad.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "Fp(5) contradicted pre-state goal must emit warning: {:?}",
        fp_bad.findings
    );

    // 3. 混在連言（事前 conjunct は成立） -> 誤警告なし
    let mc_sat = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76E.mixed_conj_satisfied_pre",
            "--snapshot",
            "v1",
            "--target",
            "L76E.ok_q",
        ],
    ))?;
    assert_eq!(mc_sat.exit_code, 1, "expected refuted: {mc_sat:?}");
    assert!(
        !mc_sat.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "satisfied pre-state conjunct inside mixed conjunction must not emit false warning: {:?}",
        mc_sat.findings
    );

    // 4. 混在連言（事前 conjunct が不成立） -> 警告あり
    let mc_bad = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76E.mixed_conj_contradicted_pre",
            "--snapshot",
            "v1",
            "--target",
            "L76E.ok_q",
        ],
    ))?;
    assert_eq!(mc_bad.exit_code, 1, "expected refuted: {mc_bad:?}");
    assert!(
        mc_bad.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "contradicted pre-state conjunct inside mixed conjunction must emit warning: {:?}",
        mc_bad.findings
    );

    // 5. 有限修復 (Bool) の事前状態参照不成立 -> 警告あり
    let bool_bad = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L76E.finite_bool_pre_goal",
            "--snapshot",
            "v1",
            "--target",
            "L76E.ok_q",
        ],
    ))?;
    assert_eq!(bool_bad.exit_code, 1, "expected refuted: {bool_bad:?}");
    assert!(
        bool_bad.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot)),
        "finite Bool repair contradicted pre-state goal must emit warning: {:?}",
        bool_bad.findings
    );

    Ok(())
}
