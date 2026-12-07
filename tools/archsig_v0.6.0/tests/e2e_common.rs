//! 実バイナリ起動・一時ワークスペース RAII・`archsig.response/1` エンベロープ検証ヘルパ。

use archsig_common::json::{JNode, JValue, parse};
use archsig_common::test_support::TempDir;
use std::path::{Path, PathBuf};
use std::process::Command;

pub type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

pub struct TempWs {
    _dir: TempDir,
    pub root: PathBuf,
}

impl TempWs {
    pub fn new(prefix: &str) -> TRes<Self> {
        let dir = TempDir::try_new(&format!("bin_e2e_{prefix}"))?;
        let root = dir.path.clone();
        Ok(Self { _dir: dir, root })
    }

    pub fn write(&self, rel: &str, body: &str) -> TRes {
        self._dir.try_write(rel, body)?;
        Ok(())
    }

    pub fn setup_ws(&self, schema: &str, law: &str, map: &str) -> TRes {
        self.write(
            "archsig.workspace",
            "workspace TestWs {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
        )?;
        self.write("schemas/s.atoms", schema)?;
        self.write("laws/l.law", law)?;
        self.write("maps/m.archmap", map)?;
        if !self.root.join("src/main.rs").exists() {
            self.write(
                "src/main.rs",
                "fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
            )?;
        }
        Ok(())
    }
}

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
    let node = parse(trimmed.as_bytes()).map_err(|e| format!("invalid JSON output: {:?}", e))?;
    let format = str_field(&node, "format")?;
    if format != "archsig.response/1" {
        return Err(format!("unexpected envelope format `{format}`"));
    }
    let _ = str_field(&node, "semantics")?;
    let _ = str_field(&node, "command")?;
    let _ = str_field(&node, "verdict")?;
    let _ = str_field(&node, "summary")?;
    let env_code = num_field(&node, "exit_code")?;
    if env_code != i64::from(out.exit_code) {
        return Err(format!(
            "envelope exit_code {env_code} != process exit_code {}",
            out.exit_code
        ));
    }
    Ok(node)
}
