//! Issue #6928: `record --complete` / `lock --locked` / `verify` / `solve` / `compose --migrate` /
//! `verify --closed-scope` 実 CLI E2E 回帰テスト。

use crate::common;

use archsig_ir::{UndeterminedCode, Verdict, WireJsonExt};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn e2e_complete_lock_open_domain_quantifier_migrate_and_closed_scope() -> TRes {
    let ws = TempWs::new("issue6928_e2e")?;
    let schema = r#"
schema App version 1 {
  data Tier "tier" { Free "free"; Pro "pro"; }
  entity Account "account" {
    tier: Tier "tier";
    active: Bool "active";
    busy: Q "busy";
    quota: Q "quota";
  }
}
"#;
    let law = r#"
law Policy using App {
  expose patch_busy(a: Account) { reads a.busy; }
  expose patch_quota(a: Account) { reads a.quota; }

  invariant required all_accounts_ok(a: Account) {
    forall x: Account . x.quota >= 0
  }
  invariant required quota_eq(a: Account) {
    a.quota == 10
  }
  invariant required amb_busy_zero(a: Account) {
    a.busy == 0
  }
  invariant required active_tier(a: Account) {
    (a.active == true and a.tier == Tier.Pro) or (a.active == false and a.tier == Tier.Free)
  }

  change fix_tier(a: Account) {
    allow a.tier = Tier.Pro cost 1;
    allow a.tier = Tier.Free cost 1;
    fix a.active;
    fix a.busy;
    fix a.quota;
  }
  change fix_nothing(a: Account) {
    fix a.busy;
    fix a.quota;
  }

  operation drain(a: Account) when a.busy == 1 {
    a.busy' = 0;
  }
  migration direct_bad(a: Account) {
    max_steps 1;
    phase live resource 1 when a.busy == 1;
    phase stopped resource 1 when a.busy == 0;
    step hop from live to stopped changes [a.busy] cost 1 width 1;
  }
  migration two_routes(a: Account) {
    max_steps 2;
    phase s0 resource 1;
    phase s1 resource 1;
    phase s2 resource 1;
    step e1a from s0 to s1 changes [a.busy] cost 1 width 1;
    step e1b from s0 to s1 changes [a.quota] cost 1 width 1;
    step e2 from s1 to s2 changes [a.busy] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap AppMap using App {
  origin sa observed via static_analysis @ "src/main.rs:1-4";
  snapshot s1 by sa {
    subject acc1: Account { tier = Tier.Free; active = true; busy = 1; quota = 5; }
  }
  snapshot s_part by sa {
    subject acc_p: Account { tier = Tier.Pro; busy = 1; quota = 5; }
  }
  snapshot s_closed by sa {
    subject acc_c: Account { tier = Tier.Pro; active = true; busy = 1; quota = -1; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. Lock init
    let lock_out = cli(&ws, &["lock"]);
    assert_eq!(
        parse_env(&lock_out)?.verdict,
        Verdict::Established,
        "lock={}",
        lock_out.stdout
    );

    // 2. Verify without `complete Account` -> Undetermined (unobserved_dependency)
    //    and returned `--origin` command in `next_actions` works directly when executed.
    let ver_uncov = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_uncov.verdict, Verdict::Undetermined);
    assert_eq!(
        ver_uncov.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    let has_valid_origin_flag = ver_uncov.next_actions.iter().any(|a| match a {
        archsig_ir::NextAction::RunCommand { command, .. } => {
            command.contains("--complete")
                && command.contains("--origin <origin>")
                && !command.contains("--by <origin>")
        }
        _ => false,
    });
    assert!(
        has_valid_origin_flag,
        "next_actions={:?}",
        ver_uncov.next_actions
    );

    // 3. `archsig record --complete Account` -> now `verify` is Established
    let rec_comp = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--at",
            "src/main.rs:1-4",
            "--via",
            "static_analysis",
            "--complete",
            "Account",
        ],
    ))?;
    assert_eq!(rec_comp.verdict, Verdict::Established, "rec={rec_comp:?}");

    let ver_cov = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
            "--locked",
        ],
    ))?;
    assert_eq!(ver_cov.verdict, Verdict::Established);

    // 4. Modify anchored source lines -> `--locked` detects drift on complete anchor -> exit 65
    ws.write(
        "src/main.rs",
        "// shifted line\nfn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;
    let ver_drift = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
            "--locked",
        ],
    );
    assert_eq!(ver_drift.exit_code, 65, "drift={}", ver_drift.stdout);

    // Relocate lock recovers cleanly
    assert_eq!(
        parse_env(&cli(&ws, &["lock", "--relocate"]))?.verdict,
        Verdict::Established
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "s1",
                "--target",
                "Policy.all_accounts_ok",
                "--locked",
            ],
        ))?
        .verdict,
        Verdict::Established
    );

    // 5. `solve` on `s_part` and `plan-obs --change` without `--interpretation`
    let slv = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Policy.fix_tier",
            "--target",
            "Policy.active_tier",
            "--snapshot",
            "s_part",
            "--full-evidence",
        ],
    );
    let e_slv = parse_env(&slv)?;
    assert_eq!(e_slv.verdict, Verdict::Undetermined);
    assert!(slv.stdout.contains("quantifier_hierarchy"));

    let po_chg = cli(
        &ws,
        &[
            "plan-obs",
            "--snapshot",
            "s_part",
            "--change",
            "Policy.fix_tier",
            "--target",
            "Policy.active_tier",
            "--full-evidence",
        ],
    );
    let e_po = parse_env(&po_chg)?;
    assert_eq!(
        e_po.verdict,
        Verdict::Established,
        "po_chg={}",
        po_chg.stdout
    );
    assert!(po_chg.stdout.contains("quantifier_hierarchy"));

    // 6. `compose --migrate` (equal-cost paths + protocol violation)
    let mig_opt = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "Policy.two_routes",
            "--max-steps",
            "2",
        ],
    ))?;
    assert_eq!(mig_opt.verdict, Verdict::Established);
    assert!(mig_opt.candidates.len() >= 2);

    let mig_bad = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "Policy.direct_bad",
            "--max-steps",
            "1",
        ],
    ))?;
    assert_eq!(mig_bad.verdict, Verdict::Refuted, "mig_bad={mig_bad:?}");

    // 7. `verify --closed-scope` with `--bind` rejected with exit 64 (`conflicting_flags`)
    let cs_bind = cli(
        &ws,
        &[
            "verify",
            "--closed-scope",
            "--snapshot",
            "s_closed",
            "--target",
            "Policy.quota_eq",
            "--expose",
            "Policy.patch_busy,Policy.patch_quota",
            "--change",
            "Policy.fix_nothing",
            "--bind",
            "a=@s_closed/acc_c",
        ],
    );
    assert_eq!(cs_bind.exit_code, 64, "cs_bind={}", cs_bind.stdout);

    // 8. `verify --closed-scope` with 2 exposes + real ambient invariant verifies ambient_pullback_verified
    let cs = cli(
        &ws,
        &[
            "verify",
            "--closed-scope",
            "--snapshot",
            "s_closed",
            "--target",
            "Policy.quota_eq",
            "--expose",
            "Policy.patch_busy,Policy.patch_quota",
            "--change",
            "Policy.fix_nothing",
            "--full-evidence",
        ],
    );
    let cs_env = parse_env(&cs)?;
    assert_eq!(cs_env.verdict, Verdict::Refuted);
    let ev_path = ws.root.join(cs_env.evidence_ref.as_deref().unwrap());
    let ev_text = fs::read_to_string(ev_path)?;
    let ev_wire = archsig_ir::json_wire::parse_wire_json(ev_text.as_bytes())?;
    let or = ev_wire.as_obj("ev")?["certificates"].as_obj("c")?["open_repair"].as_obj("or")?;
    assert!(
        or["closed_impossibility"].as_obj("ci")?["ambient_pullback_verified"]
            .as_bool("b")
            .unwrap()
    );

    // 9. `record --remove complete Account` and `record --batch` complete registration/removal
    let rem_comp = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--remove",
            "complete",
            "Account",
        ],
    ))?;
    assert_eq!(rem_comp.verdict, Verdict::Established, "rem={rem_comp:?}");
    let ver_after_rem = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_rem.verdict, Verdict::Undetermined);

    let batch_json =
        r#"[{"snapshot":"s1","origin":"sa","at":"src/main.rs:1-4","complete":"Account"}]"#;
    ws.write("batch_complete.json", batch_json)?;
    let batch_add = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--batch",
            "batch_complete.json",
        ],
    ))?;
    assert_eq!(
        batch_add.verdict,
        Verdict::Established,
        "batch_add={batch_add:?}"
    );
    let ver_after_batch = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_batch.verdict, Verdict::Established);

    let batch_rem_json = r#"[{"snapshot":"s1","remove":"complete Account"}]"#;
    ws.write("batch_complete_rem.json", batch_rem_json)?;
    let batch_rem = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--batch",
            "batch_complete_rem.json",
        ],
    ))?;
    assert_eq!(
        batch_rem.verdict,
        Verdict::Established,
        "batch_rem={batch_rem:?}"
    );
    let ver_after_batch_rem = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_batch_rem.verdict, Verdict::Undetermined);

    // 10. CLI conflicting_flags: `record --where` without `--complete`/`--interpretation`,
    //     and `record --complete` with `--trace` -> exit 64
    let bad_where = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--where",
            "quota==acc1",
        ],
    );
    assert_eq!(bad_where.exit_code, 64, "bad_where={}", bad_where.stdout);
    let bad_comp_trace = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--trace",
            "t1",
            "--on",
            "Account",
            "--observing",
            "Q",
            "--origin",
            "sa",
            "--entry",
            "[]=0",
            "--complete",
            "Account",
        ],
    );
    assert_eq!(
        bad_comp_trace.exit_code, 64,
        "bad_comp_trace={}",
        bad_comp_trace.stdout
    );

    Ok(())
}
