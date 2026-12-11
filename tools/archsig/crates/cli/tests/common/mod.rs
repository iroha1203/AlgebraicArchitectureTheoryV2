//! `archsig-cli` E2E テスト共通ヘルパ。

use archsig_cli::{CliOutput, run_cli};
pub use archsig_common::test_support::TempWs;
use archsig_ir::{RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope};
use std::error::Error;

pub type TRes<T = ()> = Result<T, Box<dyn Error>>;

pub fn cli(ws: &TempWs, args: &[&str]) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli(&owned, &ws.root)
}

pub fn parse_env(out: &CliOutput) -> TRes<ResponseEnvelope> {
    let line = out.stdout.trim_end_matches('\n');
    let env = ResponseEnvelope::from_json_bytes(line.as_bytes())?;
    assert_eq!(env.format, RESPONSE_FORMAT);
    assert_eq!(env.semantics, RESPONSE_SEMANTICS);
    assert_eq!(env.exit_code, out.exit_code);
    Ok(env)
}
