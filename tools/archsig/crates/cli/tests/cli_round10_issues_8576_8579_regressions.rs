//! Round 10 QA Issues #8576–#8579 回帰テスト群。

use crate::common;

use archsig_ir::{DomainFindingCode, FindingCode, NextAction, Verdict, WireJsonExt};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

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
fn issue_8577_multi_subject_refuted_diagnosis_bind_guidance_and_true_unsat_controls() -> TRes {
    let ws = TempWs::new("iss8577_multi_subject_bind")?;
    ws.write("src/fleet.py", "# 30 services\n")?;
    let schema = r#"
schema FleetS version 1 {
  entity Svc "service" {
    load: Q "current load";
    cap: Q "capacity";
    max_cap: Q "hard ceiling";
  }
}
"#;
    let law = r#"
law FleetL using FleetS {
  invariant required cap_ok(s: Svc) { s.load <= s.cap and s.cap <= s.max_cap }

  change fix_svc(s: Svc, d: Q) {
    allow s.cap = s.cap + d;
  }

  change single_farkas_unsat(s: Svc, d: Q) {
    allow s.cap = s.cap + d;
    goal s.cap' >= 500;
    goal s.cap' <= 100;
  }
}
"#;
    let mut map_lines = vec![
        "archmap FleetM using FleetS {".to_owned(),
        "  origin sa observed via static_analysis @ \"src/fleet.py:1-1\";".to_owned(),
        "  snapshot v1 by sa {".to_owned(),
    ];
    for i in 1..=30 {
        let (load, max_cap) = match i {
            7 => (150, 200),
            19 => (140, 200),
            26 => (160, 200),
            _ => (50, 110),
        };
        map_lines.push(format!(
            "    subject svc_{i:02}: Svc by sa @ \"src/fleet.py:1-1\" {{ load = {load}; cap = 100; max_cap = {max_cap}; }}"
        ));
    }
    map_lines.push("  }".to_owned());
    map_lines.push("}".to_owned());
    ws.setup_ws(schema, law, &map_lines.join("\n"))?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 3 個体同時違反に対する無バインド solve -> exit 1 + out_of_scope_subject_violations + 3 件の --bind 誘導
    let res = parse_env(&cli(
        &ws,
        &["solve", "--change", "FleetL.fix_svc", "--snapshot", "v1"],
    ))?;
    assert_eq!(res.exit_code, 1, "expected exit 1 refuted: {res:?}");
    assert_eq!(res.verdict, Verdict::Refuted);
    let diag = res
        .findings
        .iter()
        .find(|f| f.code == FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations))
        .expect("#8577 must emit out_of_scope_subject_violations finding");
    let detail = diag.detail.as_obj("diag.detail")?;
    let out_of_scope: Vec<&str> = detail
        .get("out_of_scope_subjects")
        .and_then(|v| v.as_arr("out_of_scope_subjects").ok())
        .expect("out_of_scope_subjects")
        .iter()
        .filter_map(|v| v.as_str("subj").ok())
        .collect();
    assert_eq!(out_of_scope, vec!["svc_07", "svc_19", "svc_26"]);

    let bind_cmds: Vec<&str> = res
        .next_actions
        .iter()
        .filter_map(|a| match a {
            NextAction::RunCommand { command, .. } if command.contains("--bind ") => {
                Some(command.as_str())
            }
            _ => None,
        })
        .collect();
    assert!(
        bind_cmds.len() >= 3,
        "expected >= 3 --bind next_actions, got: {bind_cmds:?}"
    );
    assert!(bind_cmds.iter().any(|c| c.contains("--bind s=@v1/svc_07")));
    assert!(bind_cmds.iter().any(|c| c.contains("--bind s=@v1/svc_19")));
    assert!(bind_cmds.iter().any(|c| c.contains("--bind s=@v1/svc_26")));

    // 2. 提案された --bind コマンドをそのまま実行すると各違反個体の修復候補が得られること
    for subj in ["svc_07", "svc_19", "svc_26"] {
        let bind_arg = format!("s=@v1/{subj}");
        let bound = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                "FleetL.fix_svc",
                "--snapshot",
                "v1",
                "--bind",
                &bind_arg,
            ],
        ))?;
        assert_eq!(
            bound.exit_code, 0,
            "bound solve for {subj} must succeed: {bound:?}"
        );
        assert_eq!(bound.verdict, Verdict::Established);
    }

    // 3. refuted ハンドルに対する explain がオフラインで整合動作すること
    let handle = res.handle.as_deref().expect("refuted handle");
    let exp = cli(&ws, &["explain", handle, "-H"]);
    assert_eq!(exp.exit_code, 0, "explain failed: {}", exp.stderr);

    // 4. 負例 A: 単一個体の真の Farkas 矛盾では out_of_scope_subject_violations を誤発火しないこと
    let ws_single_q = TempWs::new("iss8577_single_farkas_unsat")?;
    ws_single_q.write("src/fleet.py", "# single service\n")?;
    let map_single = r#"
archmap FleetM using FleetS {
  origin sa observed via static_analysis @ "src/fleet.py:1-1";
  snapshot v1 by sa {
    subject svc_01: Svc by sa @ "src/fleet.py:1-1" { load = 50; cap = 100; max_cap = 200; }
  }
}
"#;
    ws_single_q.setup_ws(schema, law, map_single)?;
    assert_eq!(parse_env(&cli(&ws_single_q, &["lock"]))?.exit_code, 0);
    let farkas_res = parse_env(&cli(
        &ws_single_q,
        &[
            "solve",
            "--change",
            "FleetL.single_farkas_unsat",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(farkas_res.exit_code, 1);
    assert_eq!(farkas_res.verdict, Verdict::Refuted);
    assert!(
        !farkas_res
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations)),
        "true single-subject Farkas UNSAT must not emit out_of_scope_subject_violations: {:?}",
        farkas_res.findings
    );

    // 5. 負例 B: 単一個体の真の SNF 整数可除性 UNSAT (2*d == 1) でも誤分類しないこと
    let ws_snf = TempWs::new("iss8577_single_snf_unsat")?;
    ws_snf.write("src/fleet.py", "# single Z service\n")?;
    let schema_z = r#"
schema FleetZ version 1 {
  entity Svc "service" {
    cap: Z "capacity";
  }
}
"#;
    let law_z = r#"
law FleetLZ using FleetZ {
  invariant required cap_even(s: Svc) { s.cap == 101 }
  change snf_unsat(s: Svc, d: Z) {
    allow s.cap = s.cap + 2 * d;
  }
}
"#;
    let map_z = r#"
archmap FleetMZ using FleetZ {
  origin sa observed via static_analysis @ "src/fleet.py:1-1";
  snapshot v1 by sa {
    subject svc_01: Svc by sa @ "src/fleet.py:1-1" { cap = 100; }
  }
}
"#;
    ws_snf.setup_ws(schema_z, law_z, map_z)?;
    assert_eq!(parse_env(&cli(&ws_snf, &["lock"]))?.exit_code, 0);
    let snf_res = parse_env(&cli(
        &ws_snf,
        &["solve", "--change", "FleetLZ.snf_unsat", "--snapshot", "v1"],
    ))?;
    assert_eq!(snf_res.exit_code, 1);
    assert_eq!(snf_res.verdict, Verdict::Refuted);
    assert!(
        !snf_res
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations)),
        "true single-subject SNF UNSAT must not emit out_of_scope_subject_violations: {:?}",
        snf_res.findings
    );

    Ok(())
}

#[test]
fn issue_8578_incremental_verify_determinism_jobs_and_tamper_fail_closed() -> TRes {
    let ws = TempWs::new("iss8578_inc_det_tamper")?;
    ws.write("src/m0.py", "VAL = 10\nCAP = 100\n")?;
    ws.write("src/m1.py", "VAL = 20\nCAP = 100\n")?;
    let schema = r#"
schema S78 version 1 {
  entity M0 "mod 0" { val: Z "v"; cap: Z "c"; }
  entity M1 "mod 1" { val: Z "v"; cap: Z "c"; }
}
"#;
    let law = r#"
law L78 using S78 {
  invariant required ok0(x: M0) { x.val >= 0 and x.val <= x.cap }
  invariant required ok1(x: M1) { x.val >= 0 and x.val <= x.cap }
}
"#;
    let map = r#"
archmap M78 using S78 {
  origin sa0 observed via static_analysis @ "src/m0.py:1-2";
  origin sa1 observed via static_analysis @ "src/m1.py:1-2";
  snapshot v0 by sa0 {
    subject a0: M0 by sa0 @ "src/m0.py:1-2" { val = 10; cap = 100; }
    subject b0: M1 by sa1 @ "src/m1.py:1-2" { val = 20; cap = 100; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    let base_env = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v0", "--no-cache", "--locked"],
    ))?;
    assert_eq!(base_env.exit_code, 0);
    let h_base = base_env.handle.clone().expect("base handle");

    // 1 ファイル変更 + record + diff --impact
    ws.write("src/m0.py", "VAL = 25\nCAP = 100\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v0",
                "--origin",
                "sa0",
                "--at",
                "src/m0.py:1-2",
                "--set",
                "a0.val=25",
            ],
        ))?
        .exit_code,
        0
    );
    let diff_env = parse_env(&cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/m0.py",
            "--no-cache",
            "--locked",
        ],
    ))?;
    assert_eq!(diff_env.exit_code, 0);
    let h_diff = diff_env.handle.clone().expect("diff handle");

    // 1. --jobs 1 と --jobs 4 と --locked のバイト完全決定論一致
    let inc_j1 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
            "--locked",
            "--jobs",
            "1",
        ],
    );
    let inc_j4 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
            "--locked",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(inc_j1.exit_code, 0, "inc_j1 failed: {}", inc_j1.stdout);
    assert_eq!(
        inc_j1.stdout, inc_j4.stdout,
        "--jobs 1 and --jobs 4 must produce byte-identical stdout"
    );

    // フル verify との判定・findings 一致
    let full_env = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v0", "--no-cache", "--locked"],
    ))?;
    let inc_env = parse_env(&inc_j1)?;
    assert_eq!(inc_env.verdict, full_env.verdict);
    assert_eq!(inc_env.findings, full_env.findings);

    // 2. 改ざん検知 A: ベースライン evidence の inputs.observed_facts 内 1 バイト改ざん -> exit 65
    let ev_path = ws.root.join(format!(".archsig/evidence/{h_base}.json"));
    let orig_ev = fs::read_to_string(&ev_path)?;
    let tampered_inputs = orig_ev.replacen("\"src/m0.py\"", "\"src/m9.py\"", 1);
    assert_ne!(
        orig_ev, tampered_inputs,
        "tamper replacement must take effect"
    );
    fs::write(&ev_path, &tampered_inputs)?;
    let res_tamper_inputs = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_inputs.exit_code, 65,
        "1-byte tamper in baseline evidence inputs must exit 65: {}",
        res_tamper_inputs.stdout
    );
    fs::write(&ev_path, &orig_ev)?;

    // 3. 改ざん検知 B: ベースライン evidence の certificates 内 1 バイト改ざん -> exit 65
    let tampered_certs = orig_ev.replacen("\"checked_tuples\": 2", "\"checked_tuples\": 3", 1);
    assert_ne!(
        orig_ev, tampered_certs,
        "cert tamper replacement must take effect"
    );
    fs::write(&ev_path, &tampered_certs)?;
    let res_tamper_certs = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_certs.exit_code, 65,
        "1-byte tamper in baseline evidence certificates must exit 65: {}",
        res_tamper_certs.stdout
    );
    fs::write(&ev_path, &orig_ev)?;

    // 4. 改ざん検知 C: ベースライン store/<h_base>.json 内 1 バイト改ざん -> exit 65
    let store_path = ws.root.join(format!(".archsig/store/{h_base}.json"));
    let orig_store = fs::read_to_string(&store_path)?;
    let tampered_store = orig_store.replacen("\"established\"", "\"refuted\"", 1);
    assert_ne!(
        orig_store, tampered_store,
        "store tamper replacement must take effect"
    );
    fs::write(&store_path, &tampered_store)?;
    let res_tamper_store = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_store.exit_code, 65,
        "1-byte tamper in baseline store must exit 65: {}",
        res_tamper_store.stdout
    );
    fs::write(&store_path, &orig_store)?;

    // 復元後は再び exit 0 で成功すること
    let restored = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        restored.exit_code, 0,
        "restored baseline must succeed: {}",
        restored.stdout
    );

    Ok(())
}

#[test]
fn issue_8579_duplicate_field_assignment_and_same_snapshot_cross_origin_guard() -> TRes {
    let schema = r#"
schema S79 version 1 {
  entity Svc "service" {
    timeout: Z "timeout";
    retries: Z "retries";
  }
}
"#;
    let law = r#"
law L79 using S79 {
  invariant required ok(s: Svc) { s.timeout >= 1 and s.retries >= 0 }
}
"#;

    // 1. subject ブロック内重複フィールド代入 -> status / verify ともに exit 65 (duplicate_field_assignment)
    let ws_dup_subj = TempWs::new("iss8579_dup_subject")?;
    ws_dup_subj.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_dup_subj = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      timeout = 60;
      retries = 3;
    }
  }
}
"#;
    ws_dup_subj.setup_ws(schema, law, map_dup_subj)?;
    for cmd in [&["status"][..], &["verify", "--snapshot", "v1"][..]] {
        let out = cli(&ws_dup_subj, cmd);
        assert_eq!(
            out.exit_code, 65,
            "duplicate field in subject must exit 65 on {cmd:?}: {}",
            out.stdout
        );
        assert!(
            out.stdout.contains("duplicate_field_assignment"),
            "expected duplicate_field_assignment code: {}",
            out.stdout
        );
    }

    // 2. update ブロック内重複フィールド代入 -> exit 65 (duplicate_field_assignment)
    let ws_dup_upd = TempWs::new("iss8579_dup_update")?;
    ws_dup_upd.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_dup_upd = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin hum observed via human_adopted @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by hum @ "src/svc.py:1-2" {
      timeout = 45;
      timeout = 60;
    }
  }
}
"#;
    ws_dup_upd.setup_ws(schema, law, map_dup_upd)?;
    let out_dup_upd = cli(&ws_dup_upd, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_dup_upd.exit_code, 65, "{}", out_dup_upd.stdout);
    assert!(out_dup_upd.stdout.contains("duplicate_field_assignment"));

    // 3. 同一スナップショット内で static_analysis 確定値を異由来 llm_candidate update で矛盾上書き -> exit 65 (cross_origin_overwrite_blocked)
    let ws_guard = TempWs::new("iss8579_cross_origin_guard")?;
    ws_guard.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_guard = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = 60;
    }
  }
}
"#;
    ws_guard.setup_ws(schema, law, map_guard)?;
    let out_guard = cli(&ws_guard, &["verify", "--snapshot", "v1"]);
    assert_eq!(
        out_guard.exit_code, 65,
        "cross-origin llm_candidate overwrite in same snapshot must exit 65: {}",
        out_guard.stdout
    );
    assert!(
        out_guard.stdout.contains("cross_origin_overwrite_blocked"),
        "expected cross_origin_overwrite_blocked: {}",
        out_guard.stdout
    );
    assert!(
        out_guard.stdout.contains("triage") && out_guard.stdout.contains("candidate"),
        "error message should guide to candidate + triage: {}",
        out_guard.stdout
    );

    // 3b. proposed スナップショット内でも static_analysis / human_adopted 確定値への異由来 proposed llm_candidate 矛盾上書きは exit 65
    let ws_guard_prop = TempWs::new("iss8579_cross_origin_guard_proposed")?;
    ws_guard_prop.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_guard_prop = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm proposed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1_prop by llm {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = 60;
    }
  }
}
"#;
    ws_guard_prop.setup_ws(schema, law, map_guard_prop)?;
    let out_guard_prop = cli(&ws_guard_prop, &["verify", "--snapshot", "v1_prop"]);
    assert_eq!(out_guard_prop.exit_code, 65, "{}", out_guard_prop.stdout);
    assert!(
        out_guard_prop
            .stdout
            .contains("cross_origin_overwrite_blocked"),
        "proposed snapshot cross-origin overwrite must also emit cross_origin_overwrite_blocked: {}",
        out_guard_prop.stdout
    );

    // 4. 負例（正当運用）:
    //    (a) 別スナップショット間 extends + llm_candidate update
    //    (b) 同一スナップショット内 candidate 併存
    //    (c) 同一スナップショット内 human_adopted による確定更新
    //    (d) 同値 llm_candidate update の再記録（保護由来降格なしは単体テストでも検証済み）
    let ws_ok = TempWs::new("iss8579_allowed_evolutions")?;
    ws_ok.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_ok = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin hum observed via human_adopted @ "src/svc.py:1-2";
  origin llm_obs observed via llm_candidate @ "src/svc.py:1-2";
  origin llm proposed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm_obs @ "src/svc.py:1-2" {
      timeout = 30;
    }
    update api by hum @ "src/svc.py:1-2" {
      retries = 5;
    }
    candidate api.timeout = 90 by llm @ "src/svc.py:1-2";
  }
  snapshot v2 extends v1 by llm {
    update api by llm @ "src/svc.py:1-2" {
      timeout = 45;
    }
  }
}
"#;
    ws_ok.setup_ws(schema, law, map_ok)?;
    assert_eq!(parse_env(&cli(&ws_ok, &["lock"]))?.exit_code, 0);
    let v1 = parse_env(&cli(&ws_ok, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(v1.exit_code, 0, "v1 allowed evolutions must pass: {v1:?}");
    let v2 = parse_env(&cli(&ws_ok, &["verify", "--snapshot", "v2"]))?;
    assert_eq!(v2.exit_code, 0, "v2 extends+update must pass: {v2:?}");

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

#[test]
fn issue_8577_param_type_collision_other_type_bound_and_on_propagation() -> TRes {
    let ws = TempWs::new("iss8577_collisions")?;
    ws.write("src/sys.py", "# svc + db\n")?;
    let schema = r#"
schema S77C version 1 {
  entity Svc "service" {
    load: Q "load";
    cap: Q "cap";
    max_cap: Q "max_cap";
  }
  entity Db "database" {
    conns: Q "conns";
    limit: Q "limit";
  }
}
"#;
    let law = r#"
law L77C using S77C {
  invariant required cap_ok(s: Svc) { s.load <= s.cap and s.cap <= s.max_cap }
  invariant required db_ok(s: Db) { s.conns <= s.limit }
  invariant required db_ok_distinct(db: Db) { db.conns <= db.limit }

  change fix_svc(s: Svc, d: Q) {
    allow s.cap = s.cap + d;
  }
}
"#;
    let map = r#"
archmap M77C using S77C {
  origin sa observed via static_analysis @ "src/sys.py:1-1";
  snapshot v1 by sa {
    subject svc_a: Svc by sa @ "src/sys.py:1-1" { load = 150; cap = 100; max_cap = 200; }
    subject svc_b: Svc by sa @ "src/sys.py:1-1" { load = 160; cap = 100; max_cap = 200; }
    subject svc_ok: Svc by sa @ "src/sys.py:1-1" { load = 50; cap = 100; max_cap = 110; }
    subject db_1: Db by sa @ "src/sys.py:1-1" { conns = 200; limit = 100; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 同名異型パラメータ `db_ok(s: Db)` が active_targets に共存し、Db 側にも違反がある場合:
    //    `--bind s=@v1/svc_a` だけだと `binding_type_mismatch` (exit 64) になるため、
    //    提案コマンドは `--target L77C.cap_ok` へ安全に絞り込まれ、そのまま実行して exit 0 で成功すること。
    let res = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L77C.fix_svc",
            "--snapshot",
            "v1",
            "--target",
            "L77C.cap_ok",
            "--target",
            "L77C.db_ok",
        ],
    ))?;
    assert_eq!(res.exit_code, 1, "expected refuted: {res:?}");
    let diag = res
        .findings
        .iter()
        .find(|f| f.code == FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations))
        .expect("must emit out_of_scope_subject_violations");
    let detail = diag.detail.as_obj("diag.detail")?;
    let oos_subjects: Vec<&str> = detail
        .get("out_of_scope_subjects")
        .and_then(|v| v.as_arr("out_of_scope_subjects").ok())
        .expect("out_of_scope_subjects")
        .iter()
        .filter_map(|v| v.as_str("v").ok())
        .collect();
    assert!(
        oos_subjects.contains(&"db_1")
            && oos_subjects.contains(&"svc_a")
            && oos_subjects.contains(&"svc_b"),
        "out_of_scope_subjects must include svc_a, svc_b, and other-type db_1: {oos_subjects:?}"
    );
    let bind_cmd = res
        .next_actions
        .iter()
        .find_map(|a| match a {
            NextAction::RunCommand { command, .. } if command.contains("--bind s=@v1/svc_a") => {
                Some(command.as_str())
            }
            _ => None,
        })
        .expect("must suggest --bind s=@v1/svc_a");
    assert!(
        bind_cmd.contains("--target L77C.cap_ok"),
        "suggested command must narrow --target to avoid db_ok(s: Db) type mismatch: {bind_cmd}"
    );
    assert!(
        !bind_cmd.contains("L77C.db_ok"),
        "suggested command must exclude colliding db_ok: {bind_cmd}"
    );
    let tokens: Vec<&str> = bind_cmd
        .split_whitespace()
        .skip(1) // skip "archsig"
        .collect();
    let exec_suggested = parse_env(&cli(&ws, &tokens))?;
    assert_eq!(
        exec_suggested.exit_code, 0,
        "suggested command must execute cleanly without exit 64: {bind_cmd} -> {exec_suggested:?}"
    );

    // 2. 既に `--bind s=@v1/svc_a` を指定した状態で他型 `db_1` 違反 (異名パラメータ db_ok_distinct) により
    //    Refuted になる場合も `out_of_scope_subject_violations` で診断され `out_of_scope_subjects` に `db_1` が記録されること。
    let bound_refuted = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L77C.fix_svc",
            "--snapshot",
            "v1",
            "--bind",
            "s=@v1/svc_a",
            "--target",
            "L77C.cap_ok",
            "--target",
            "L77C.db_ok_distinct",
        ],
    ))?;
    assert_eq!(
        bound_refuted.exit_code, 1,
        "expected refuted: {bound_refuted:?}"
    );
    let bound_diag = bound_refuted
        .findings
        .iter()
        .find(|f| f.code == FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations))
        .expect(
            "bound solve with out-of-scope db_1 violation must emit out_of_scope_subject_violations",
        );
    let bound_oos: Vec<&str> = bound_diag
        .detail
        .as_obj("detail")?
        .get("out_of_scope_subjects")
        .and_then(|v| v.as_arr("out_of_scope_subjects").ok())
        .expect("out_of_scope_subjects")
        .iter()
        .filter_map(|v| v.as_str("v").ok())
        .collect();
    assert!(
        bound_oos.contains(&"db_1") && !bound_oos.contains(&"svc_a"),
        "bound out_of_scope_subjects must exclude bound svc_a and include db_1: {bound_oos:?}"
    );

    // 3. --on <handle> 指定時、提案コマンドに --on <handle> が保持されること
    let fix_a = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L77C.fix_svc",
            "--snapshot",
            "v1",
            "--bind",
            "s=@v1/svc_a",
            "--target",
            "L77C.cap_ok",
        ],
    ))?;
    assert_eq!(fix_a.exit_code, 0);
    let h_a = format!("{}#0", fix_a.handle.as_deref().expect("handle"));
    let on_both = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "L77C.fix_svc",
            "--snapshot",
            "v1",
            "--on",
            &h_a,
            "--target",
            "L77C.cap_ok",
            "--target",
            "L77C.db_ok",
        ],
    ))?;
    assert_eq!(
        on_both.exit_code, 1,
        "expected refuted with --on: {on_both:?}"
    );
    let propagated = on_both.next_actions.iter().any(|a| match a {
        NextAction::RunCommand { command, .. } => {
            command.contains(&format!("--on {h_a}")) && command.contains("--bind s=@v1/svc_b")
        }
        _ => false,
    });
    assert!(
        propagated,
        "suggested command must propagate --on {h_a}: {:?}",
        on_both.next_actions
    );

    Ok(())
}

#[test]
fn issue_8579_remove_missing_provenance_preservation_and_llm_over_llm() -> TRes {
    let schema = r#"
schema S79E version 1 {
  entity Svc "service" {
    timeout: Z "timeout";
    retries: Z "retries";
  }
}
"#;
    let law = r#"
law L79E using S79E {
  invariant required ok(s: Svc) { s.timeout >= 100 }
}
"#;

    // 1. update で missing を代入して保護済み static_analysis 値を消す操作 -> cross_origin_overwrite_blocked (exit 65)
    let ws_miss = TempWs::new("iss8579_missing_overwrite")?;
    ws_miss.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_miss = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = missing;
    }
  }
}
"#;
    ws_miss.setup_ws(schema, law, map_miss)?;
    let out_miss = cli(&ws_miss, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_miss.exit_code, 65, "{}", out_miss.stdout);
    assert!(
        out_miss.stdout.contains("cross_origin_overwrite_blocked"),
        "overwriting protected field with missing must emit cross_origin_overwrite_blocked: {}",
        out_miss.stdout
    );

    // 2. 同値 llm_candidate update 再記録後、MaterializedField の provenance (origin_id) が static_analysis のまま保持されること
    //    (違反レポートの locations[].origin_id が `sa` のまま維持されることで外部観測できる)
    let ws_prov = TempWs::new("iss8579_same_value_provenance")?;
    ws_prov.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_prov = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-1";
  origin llm observed via llm_candidate @ "src/svc.py:2-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-1" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:2-2" {
      timeout = 30;
    }
  }
}
"#;
    ws_prov.setup_ws(schema, law, map_prov)?;
    assert_eq!(parse_env(&cli(&ws_prov, &["lock"]))?.exit_code, 0);
    let ver_prov = parse_env(&cli(&ws_prov, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(ver_prov.exit_code, 1, "timeout=30 violates >=100");
    let viol = ver_prov
        .findings
        .iter()
        .find(|f| f.code == FindingCode::Domain(DomainFindingCode::InvariantViolated))
        .expect("invariant_violated finding");
    assert!(
        !viol.locations.is_empty(),
        "violation must carry provenance locations"
    );
    assert!(
        viol.locations.iter().all(|loc| loc.origin_id == "sa"),
        "same-value llm_candidate re-record must NOT downgrade static_analysis origin_id: {:?}",
        viol.locations
    );

    // 3. 同一スナップショット内で llm_candidate が別の llm_candidate 値を更新するのは許可されること +
    //    remove field / remove subject 後の再代入も許可されること
    let ws_llm = TempWs::new("iss8579_llm_over_llm_and_remove")?;
    ws_llm.write("src/svc.py", "TIMEOUT = 150\nRETRIES = 3\n")?;
    let map_llm = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm1 observed via llm_candidate @ "src/svc.py:1-2";
  origin llm2 observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by llm1 @ "src/svc.py:1-2" {
      timeout = 120;
      retries = 3;
    }
    update api by llm2 @ "src/svc.py:1-2" {
      timeout = 150;
    }
    subject tmp: Svc by sa @ "src/svc.py:1-2" {
      timeout = 100;
      retries = 1;
    }
    remove tmp.timeout;
    update tmp by llm1 @ "src/svc.py:1-2" {
      timeout = 200;
    }
    subject tmp2: Svc by sa @ "src/svc.py:1-2" {
      timeout = 100;
      retries = 1;
    }
    remove subject tmp2;
    subject tmp2: Svc by llm1 @ "src/svc.py:1-2" {
      timeout = 250;
      retries = 2;
    }
  }
}
"#;
    ws_llm.setup_ws(schema, law, map_llm)?;
    assert_eq!(parse_env(&cli(&ws_llm, &["lock"]))?.exit_code, 0);
    let ver_llm = parse_env(&cli(&ws_llm, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(
        ver_llm.exit_code, 0,
        "llm over llm and update after remove field/subject must pass: {ver_llm:?}"
    );

    Ok(())
}
