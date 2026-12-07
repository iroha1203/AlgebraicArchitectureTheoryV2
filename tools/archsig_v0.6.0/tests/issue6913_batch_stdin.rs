//! Issue #6913 E2E 実バイナリ回帰テスト:
//! `archsig record --batch -` の stdin パイプ入力・原子的失敗ロールバックを検証する。

use crate::e2e_common::{TRes, TempWs, arr_field, parse_envelope, str_field};
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

fn run_bin_with_stdin(
    ws: &TempWs,
    args: &[&str],
    stdin_data: &str,
) -> TRes<crate::e2e_common::BinOutput> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_archsig"))
        .current_dir(&ws.root)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut sin) = child.stdin.take() {
        sin.write_all(stdin_data.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    let exit_code = out
        .status
        .code()
        .ok_or("process terminated without exit code")?;
    Ok(crate::e2e_common::BinOutput {
        exit_code,
        stdout: String::from_utf8(out.stdout)?,
        stderr: String::from_utf8(out.stderr)?,
    })
}

#[test]
fn record_batch_stdin_reads_jsonl_and_rolls_back_on_error() -> TRes {
    let ws = TempWs::new("batch_stdin")?;
    ws.setup_ws(
        "schema S version 1 {\n  entity Invoice {\n    amount: Z \"amt\";\n    discount: Z \"disc\";\n  }\n}\n",
        "law L using S {\n  invariant required cap(i: Invoice) { i.discount <= i.amount }\n}\n",
        "archmap M using S {\n}\n",
    )?;
    ws.write(
        "src/main.rs",
        "fn line1() {}\nfn line2() {}\nfn line3() {}\n",
    )?;

    let stdin_ok = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"subject\":\"inv1:Invoice\",\"set\":{\"amount\":\"100\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:2-2\",\"subject\":\"inv1:Invoice\",\"set\":{\"discount\":\"15\"}}\n"
    );
    let out = run_bin_with_stdin(&ws, &["record", "--batch", "-"], stdin_ok)?;
    assert_eq!(
        out.exit_code, 0,
        "stdin batch failed: stdout={} stderr={}",
        out.stdout, out.stderr
    );
    let env = parse_envelope(&out)?;
    assert_eq!(str_field(&env, "verdict")?, "established");

    let map = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map.contains("subject inv1: Invoice by sa_stdin @ \"src/main.rs:1-1\""),
        "unexpected map:\n{map}"
    );
    assert!(map.contains("amount = 100;"), "unexpected map:\n{map}");
    assert!(
        map.contains("discount = 15 @ \"src/main.rs:2-2\";"),
        "unexpected map:\n{map}"
    );
    let lock = fs::read_to_string(ws.root.join("archsig.lock"))?;
    assert!(lock.contains("1-1"));
    assert!(lock.contains("2-2"));

    // 失敗バッチを stdin で与えた場合は exit 65 で原子的ロールバック
    let bad_stdin = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:3-3\",\"subject\":\"inv2:Invoice\",\"set\":{\"amount\":\"50\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:999-999\",\"subject\":\"inv2:Invoice\",\"set\":{\"discount\":\"5\"}}\n"
    );
    let fail = run_bin_with_stdin(&ws, &["record", "--batch", "-"], bad_stdin)?;
    assert_eq!(fail.exit_code, 65);
    let fail_env = parse_envelope(&fail)?;
    let issues = arr_field(&fail_env, "issues")?;
    assert!(!issues.is_empty());
    assert_eq!(fs::read_to_string(ws.root.join("maps/m.archmap"))?, map);
    assert_eq!(fs::read_to_string(ws.root.join("archsig.lock"))?, lock);
    Ok(())
}
