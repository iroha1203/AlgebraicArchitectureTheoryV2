//! `archsig-cli` 統合テスト共通のインライン DSL ワークスペース・フィクスチャ構築ヘルパ群。
#![allow(dead_code)]

use crate::common::{TRes, TempWs};
use std::fmt::Write as _;

/// 2 不変条件（`balance_nonneg` / `tier_valid`）と未モデル化ファイル `src/unmodeled.rs` を備えた銀行ワークスペース。
pub fn write_two_invariant_workspace(ws: &TempWs, balance_val: i64, tier_val: i64) -> TRes {
    ws.write(
        "src/balance.rs",
        &format!("pub const BALANCE: i64 = {balance_val};\n"),
    )?;
    ws.write(
        "src/tier.rs",
        &format!("pub const TIER: i64 = {tier_val};\n"),
    )?;
    ws.write("src/unmodeled.rs", "pub fn helper() -> i64 { 42 }\n")?;
    ws.write(
        "archsig.workspace",
        r#"workspace BankApp {
  root ".";
  schemas ["schemas/bank.atoms"];
  laws ["laws/bank.law"];
  maps ["maps/bank.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws.write(
        "schemas/bank.atoms",
        r#"schema Bank version 1 {
  entity Account "account" {
    balance: Z "balance";
    tier: Z "tier";
  }
}
"#,
    )?;
    ws.write(
        "laws/bank.law",
        r#"law BankLaw using Bank {
  invariant required balance_nonneg(a: Account) {
    a.balance >= 0
  }

  invariant required tier_valid(a: Account) {
    a.tier >= 1 and a.tier <= 3
  }
}
"#,
    )?;
    ws.write(
        "maps/bank.archmap",
        &format!(
            r#"archmap BankMap using Bank {{
  origin bal_src observed via static_analysis @ "src/balance.rs:1-1";
  origin tier_src observed via static_analysis @ "src/tier.rs:1-1";
  snapshot s0 by bal_src {{
    subject acc1: Account by bal_src {{
      balance = {balance_val} by bal_src;
      tier = {tier_val} by tier_src;
    }}
  }}
}}
"#
        ),
    )?;
    Ok(())
}

/// 論文 7.2 節（2 経路出金: GenPath / ValPath + 3 候補辺 `c, g, v`）の DSL 3 ファイルを生成する。
pub fn build_sec72_workspace(c0: i64, g0: i64, v0: i64) -> (String, String, String) {
    let x0 = 7 + g0 * 42;
    let y0 = 7 + v0 * 42;
    let schema = r#"
schema Sec72 version 1 {
  entity Switches "sites" {
    c: Q "shared";
    g: Q "gen";
    v: Q "val";
  }
  entity GenPath "generation" {
    entry: Q "entry";
  }
  entity ValPath "validation" {
    entry: Q "entry";
  }
}
"#
    .to_owned();
    let law = r#"
law W72 using Sec72 {
  expose exp_gen(p: GenPath) { reads p.entry; }
  expose exp_val(p: ValPath) { reads p.entry; }

  invariant required gen_bal(s: Switches, p: GenPath) {
    p.entry == 7 + s.g * 42 and p.entry + s.c * 42 == 49
  }
  invariant required val_bal(s: Switches, p: ValPath) {
    p.entry == 7 + s.v * 42 and p.entry + s.c * 42 == 49
  }

  change place_all(s: Switches, gp: GenPath, vp: ValPath, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.c = vc cost 1;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }

  change place_gv_only(s: Switches, gp: GenPath, vp: ValPath, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }

  change place_c_only(s: Switches, gp: GenPath, vp: ValPath, vc: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.c = vc cost 1;
  }

  change place_none(gp: GenPath, vp: ValPath, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
  }
}
"#
    .to_owned();
    let map = format!(
        r#"
archmap M72 using Sec72 {{
  origin src observed via static_analysis @ "src/w.rs:1-1";
  snapshot v1 by src {{
    subject sw: Switches {{ c = {c0}/1; g = {g0}/1; v = {v0}/1; }}
    subject gp: GenPath {{ entry = {x0}/1; }}
    subject vp: ValPath {{ entry = {y0}/1; }}
  }}
}}
"#
    );
    (schema, law, map)
}

/// 論文 7.5 節と同構造の N パッチ 2 経路線形連鎖系 DSL 3 ファイルを生成する。
pub fn build_n_patch_chain(n: usize, target_g: i64) -> (String, String, String) {
    let mut schema = String::from(
        "schema ChainD version 1 {\n  entity Switches \"sw\" {\n    c: Q \"c\";\n    g: Q \"g\";\n    v: Q \"v\";\n  }\n",
    );
    let mut law = String::from("law SettlementD using ChainD {\n");
    let mut map = String::from(
        "archmap PilotD using ChainD {\n  origin src observed via static_analysis @ \"src/c.rs:1-1\";\n  snapshot pilot by src {\n    subject switches: Switches { c = 0/1; g = 0/1; v = 0/1; }\n",
    );
    let mut params = vec![
        "p: Switches".to_owned(),
        "c: Q".to_owned(),
        "g: Q".to_owned(),
        "v: Q".to_owned(),
    ];
    let mut allows = vec![
        "    allow p.c = c cost 1;".to_owned(),
        "    allow p.g = g cost 1;".to_owned(),
        "    allow p.v = v cost 1;".to_owned(),
    ];

    let half = n / 2;
    for (offset, route) in ['g', 'v'].iter().enumerate() {
        let mut prev = String::from("7");
        let mut total = 0i64;
        for i in 0..half {
            let id = format!("{:02}", offset * half + i);
            let last = i + 1 == half;
            let stage = format!("Stage{id}");
            if last {
                let _ = writeln!(schema, "  entity {stage} \"s\" {{ x: Q \"x\"; }}");
                let _ = writeln!(map, "    subject node{id}: {stage} {{ x = 7/1; }}");
            } else {
                let _ = writeln!(
                    schema,
                    "  entity {stage} \"s\" {{ x: Q \"x\"; y: Q \"y\"; }}"
                );
                let _ = writeln!(map, "    subject node{id}: {stage} {{ x = 7/1; y = 7/1; }}");
            }
            params.push(format!("s{id}: {stage}"));
            params.push(format!("x{id}: Q"));
            allows.push(format!("    allow s{id}.x = x{id} cost 0;"));
            if !last {
                params.push(format!("y{id}: Q"));
                allows.push(format!("    allow s{id}.y = y{id} cost 0;"));
            }
            let _ = writeln!(law, "  expose step{id}(s: {stage}) {{ reads s.x; }}");
            let mut bindings = vec!["p: Switches".to_owned(), format!("s: {stage}")];
            if i > 0 {
                let prev_id = format!("{:02}", offset * half + i - 1);
                bindings.push(format!("u: Stage{prev_id}"));
            }
            let d_val = 10 + (i as i64 % 7);
            total += d_val;
            let out_expr = if last {
                let mult = if *route == 'g' { target_g } else { 1 };
                format!("{}", 7 + total * mult)
            } else {
                "s.y".to_owned()
            };
            let _ = writeln!(
                law,
                "  invariant required rec{id}({}) {{\n    s.x == {prev} + p.{route} * {d_val} and s.x + p.c * {d_val} == {out_expr}\n  }}",
                bindings.join(", ")
            );
            prev = "u.y".to_owned();
        }
    }
    schema.push_str("}\n");
    let _ = writeln!(
        law,
        "  change place({}) {{\n{}\n  }}\n}}",
        params.join(", "),
        allows.join("\n")
    );
    map.push_str("  }\n}\n");
    (schema, law, map)
}
