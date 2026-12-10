//! 実バイナリ起動・一時ワークスペース RAII・`archsig.response/1` エンベロープ検証ヘルパ。

use archsig_common::json::{JNode, JValue, parse};
pub use archsig_common::test_support::TempWs;
use archsig_ir::{RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope};
use std::path::Path;
use std::process::Command;

pub type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

#[derive(Debug)]
pub struct BinOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

pub fn run_bin_in(dir: &Path, args: &[&str]) -> TRes<BinOutput> {
    let out = Command::new(env!("CARGO_BIN_EXE_archsig"))
        .current_dir(dir)
        .args(args)
        .output()?;
    let exit_code = out
        .status
        .code()
        .ok_or("process terminated without exit code")?;
    Ok(BinOutput {
        exit_code,
        stdout: String::from_utf8(out.stdout)?,
        stderr: String::from_utf8(out.stderr)?,
    })
}

pub fn run_bin(ws: &TempWs, args: &[&str]) -> TRes<BinOutput> {
    run_bin_in(&ws.root, args)
}

#[allow(dead_code)]
pub fn run_cli_in(dir: &Path, args: &[&str]) -> BinOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let out = archsig_cli::run_cli(&owned, dir);
    BinOutput {
        exit_code: i32::from(out.exit_code),
        stdout: out.stdout,
        stderr: out.stderr,
    }
}

pub fn field<'a>(node: &'a JNode, key: &str) -> Result<&'a JNode, String> {
    let JValue::Obj(entries) = &node.value else {
        return Err("expected JSON object".to_owned());
    };
    entries
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing JSON key `{key}`"))
}

pub fn str_field<'a>(node: &'a JNode, key: &str) -> Result<&'a str, String> {
    match &field(node, key)?.value {
        JValue::Str(s) => Ok(s.as_str()),
        other => Err(format!("expected string for `{key}`, got {other:?}")),
    }
}

pub fn num_field(node: &JNode, key: &str) -> Result<i64, String> {
    match &field(node, key)?.value {
        JValue::Num(n) => n
            .parse::<i64>()
            .map_err(|e| format!("invalid int for `{key}`: {e}")),
        other => Err(format!("expected number for `{key}`, got {other:?}")),
    }
}

pub fn arr_field<'a>(node: &'a JNode, key: &str) -> Result<&'a [JNode], String> {
    match &field(node, key)?.value {
        JValue::Arr(items) => Ok(items.as_slice()),
        other => Err(format!("expected array for `{key}`, got {other:?}")),
    }
}

pub fn parse_envelope(out: &BinOutput) -> Result<JNode, String> {
    let trimmed = out.stdout.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "empty stdout (exit={}, stderr={})",
            out.exit_code, out.stderr
        ));
    }
    let env = ResponseEnvelope::from_json_bytes(trimmed.as_bytes())
        .map_err(|e| format!("invalid response envelope: {e}"))?;
    if env.format != RESPONSE_FORMAT {
        return Err(format!("unexpected envelope format `{}`", env.format));
    }
    if env.semantics != RESPONSE_SEMANTICS {
        return Err(format!("unexpected envelope semantics `{}`", env.semantics));
    }
    if i32::from(env.exit_code) != out.exit_code {
        return Err(format!(
            "envelope exit_code {} != process exit_code {}",
            env.exit_code, out.exit_code
        ));
    }
    parse(trimmed.as_bytes()).map_err(|e| format!("invalid JSON output: {e:?}"))
}
