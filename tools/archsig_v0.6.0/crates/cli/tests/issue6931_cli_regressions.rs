//! Issue #6931: 12 パッチ結合問題の第 2 段 DAG キャッシュ再計算 `--no-cache` 1 バイト一致と
//! `compose --migrate` 反復塔 `lim^1` 大域整合障害の実 CLI 回帰テスト。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};
use std::fmt::Write as _;

fn coupled_ws_files(patch5_x2_val: i64) -> (String, String, String) {
    let mut schema = String::from("schema Cli12 version 1 {\n");
    for i in 0..12 {
        let _ = writeln!(
            schema,
            "  entity P{i:02} \"p{i}\" {{ x0: Q \"x0\"; x1: Q \"x1\"; x2: Q \"x2\"; x3: Q \"x3\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("  entity Stage \"s\" { val: Z \"v\"; }\n}\n");

    let mut law = String::from("law R12 using Cli12 {\n");
    for i in 0..12 {
        let _ = writeln!(
            law,
            "  expose exp_{i:02}(p: P{i:02}) {{ reads p.x0, p.x1, p.x2, p.x3, p.bnd, p.edge; }}"
        );
        match i {
            0 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 - p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            2 | 8 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 0 and p.x2 + p.x3 == 2 }}"
                );
            }
            5 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            _ => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
        }
        if i + 1 < 12 {
            let _ = writeln!(
                law,
                "  invariant required couple_{i:02}(a: P{i:02}, b: P{next:02}) {{ a.bnd == b.bnd }}",
                next = i + 1
            );
        }
    }
    law.push_str("  change fix_all(\n");
    for i in 0..12 {
        let _ = writeln!(
            law,
            "    p{i:02}: P{i:02}, v{i:02}_0: Q, v{i:02}_1: Q, v{i:02}_3: Q, vb_{i:02}: Q,"
        );
    }
    law.push_str("    ve_00: Q, ve_02: Q, ve_05: Q, ve_08: Q\n  ) {\n");
    for i in 0..12 {
        let _ = writeln!(law, "    allow p{i:02}.x0 = v{i:02}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x1 = v{i:02}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x3 = v{i:02}_3 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.bnd = vb_{i:02} cost 0;");
    }
    law.push_str("    allow p00.edge = ve_00 cost 2;\n");
    law.push_str("    allow p02.edge = ve_02 cost 3;\n");
    law.push_str("    allow p05.edge = ve_05 cost 4;\n");
    law.push_str("    allow p08.edge = ve_08 cost 5;\n  }\n");
    law.push_str(
        r#"  correspondence step_even(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val + 1;
  }
  correspondence step_odd(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val;
  }
  migration rollout(s: Stage) {
    max_steps 4;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [s.val] cost 1 width 1;
  }
}
"#,
    );

    let mut map = String::from(
        "archmap M12 using Cli12 {\n  origin o observed via static_analysis @ \"src/main.rs:1\";\n  snapshot v0 by o {\n    subject st: Stage { val = 0; }\n",
    );
    for i in 0..12 {
        let x2_v = if i == 5 { patch5_x2_val } else { 0 };
        let _ = writeln!(
            map,
            "    subject n{i:02}: P{i:02} {{ x0 = 0; x1 = 0; x2 = {x2_v}; x3 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");
    (schema, law, map)
}

#[test]
fn e2e_issue6931_cli_dag_cache_byte_exact_and_migrate_lim1_refuted() -> TRes {
    let ws = TempWs::new("issue6931_cli")?;
    let (s, l, m1) = coupled_ws_files(0);
    ws.setup_ws(&s, &l, &m1)?;

    // 1. 初回 --optimize scope 実行で .archsig/cache/subgraph/ に第 2 段キャッシュを生成
    let warm = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(
        parse_env(&warm)?.verdict,
        Verdict::Established,
        "{}",
        warm.stdout
    );
    let sub_dir = ws.root.join(".archsig/cache/subgraph");
    assert!(sub_dir.exists());
    assert!(std::fs::read_dir(&sub_dir)?.next().is_some());

    // 2. 1 パッチのみ編集してキャッシュ再実行 vs --no-cache で stdout と evidence.json が 1 バイト一致
    let (_, _, m2) = coupled_ws_files(9);
    ws.write("maps/m.archmap", &m2)?;
    let cached = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
            "--out",
            "out_cached",
        ],
    );
    let nocache = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
            "--no-cache",
            "--out",
            "out_nocache",
        ],
    );
    assert_eq!(cached.exit_code, 0);
    assert_eq!(cached.stdout, nocache.stdout);
    let ev_cached = std::fs::read(ws.root.join("out_cached/evidence.json"))?;
    let ev_nocache = std::fs::read(ws.root.join("out_nocache/evidence.json"))?;
    assert_eq!(ev_cached, ev_nocache);

    // 3. compose --migrate Prop 13.7 -> exit 1 + tower_lim1_obstruction
    let mig = cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "R12.rollout",
            "--correspondence",
            "R12.step_even",
            "--correspondence",
            "R12.step_odd",
            "--max-steps",
            "4",
        ],
    );
    let mig_env = parse_env(&mig)?;
    assert_eq!(mig_env.exit_code, 1, "{}", mig.stdout);
    assert_eq!(mig_env.verdict, Verdict::Refuted);
    assert!(
        mig_env
            .findings
            .iter()
            .any(|f| f.code == "tower_lim1_obstruction")
    );
    Ok(())
}
