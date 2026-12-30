//! `archsig-cli` E2E テスト共通ヘルパ。
#![allow(dead_code)]

pub mod evidence;
pub mod fixtures;

use archsig_cli::{CliOutput, run_cli, run_cli_with_control};
use archsig_common::control::Control;
pub use archsig_common::test_support::TempWs;
use archsig_ir::{RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope};
use std::error::Error;
use std::fs;
use std::path::Path;

pub type TRes<T = ()> = Result<T, Box<dyn Error>>;

pub fn cli(ws: &TempWs, args: &[&str]) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli(&owned, &ws.root)
}

pub fn cli_tuple(ws: &TempWs, args: &[&str]) -> (i32, String, String) {
    let out = cli(ws, args);
    (i32::from(out.exit_code), out.stdout, out.stderr)
}

pub fn cli_ctrl(ws: &TempWs, args: &[&str], control: Control) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli_with_control(&owned, &ws.root, control)
}

pub fn parse_env(out: &CliOutput) -> TRes<ResponseEnvelope> {
    let line = out.stdout.trim_end_matches('\n');
    let env = ResponseEnvelope::from_json_bytes(line.as_bytes())?;
    assert_eq!(env.format, RESPONSE_FORMAT);
    assert_eq!(env.semantics, RESPONSE_SEMANTICS);
    assert_eq!(env.exit_code, out.exit_code);
    Ok(env)
}

pub fn parse_env_str(stdout: &str) -> TRes<ResponseEnvelope> {
    let line = stdout.trim_end_matches('\n');
    Ok(ResponseEnvelope::from_json_bytes(line.as_bytes())?)
}

pub fn require_handle(env: &ResponseEnvelope) -> String {
    env.handle
        .clone()
        .expect("expected persistent handle on compute response")
}

pub fn copy_dir_recursive(src: &Path, dst: &Path, skip_archsig: bool) -> TRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if skip_archsig && name == ".archsig" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        if entry.file_type()?.is_dir() {
            copy_dir_recursive(&from, &to, skip_archsig)?;
        } else {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

pub fn contains_japanese(s: &str) -> bool {
    s.chars().any(|c| {
        matches!(
            c as u32,
            0x3040..=0x309F | 0x30A0..=0x30FF | 0x4E00..=0x9FFF | 0x3000..=0x303F
        )
    })
}
