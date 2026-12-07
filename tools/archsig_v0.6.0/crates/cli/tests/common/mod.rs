//! `archsig-cli` E2E テスト共通ヘルパ。

use archsig_cli::{CliOutput, run_cli};
use archsig_common::test_support::TempDir;
use archsig_ir::{RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope};
use std::error::Error;
use std::path::PathBuf;

pub type TRes<T = ()> = Result<T, Box<dyn Error>>;

pub struct TempWs {
    _dir: TempDir,
    pub root: PathBuf,
}

impl TempWs {
    pub fn new(tag: &str) -> TRes<Self> {
        let dir = TempDir::try_new(&format!("cli_test_{tag}"))?;
        let root = dir.path.clone();
        Ok(Self { _dir: dir, root })
    }

    pub fn write(&self, rel: &str, content: &str) -> TRes<PathBuf> {
        Ok(self._dir.try_write(rel, content)?)
    }

    #[allow(dead_code)]
    pub fn setup_ws(&self, schema: &str, law: &str, map: &str) -> TRes {
        self.setup_ws_extra(schema, law, map, "")
    }

    #[allow(dead_code)]
    pub fn setup_ws_extra(&self, schema: &str, law: &str, map: &str, extra_ws: &str) -> TRes {
        self.write(
            "src/main.rs",
            "fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
        )?;
        self.write(
            "archsig.workspace",
            &format!(
                "workspace T {{\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n{extra_ws}}}\n"
            ),
        )?;
        self.write("schemas/s.atoms", schema)?;
        self.write("laws/l.law", law)?;
        self.write("maps/m.archmap", map)?;
        Ok(())
    }
}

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
