//! `archsig-cli` E2E テスト共通ヘルパ。

use archsig_cli::{CliOutput, run_cli};
use archsig_ir::{RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope};
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

pub type TRes<T = ()> = Result<T, Box<dyn Error>>;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

pub struct TempWs {
    pub root: PathBuf,
}

impl TempWs {
    pub fn new(tag: &str) -> TRes<Self> {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archsig_cli_test_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self { root: dir })
    }

    pub fn write(&self, rel: &str, content: &str) -> TRes<PathBuf> {
        let p = self.root.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, content)?;
        Ok(p)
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

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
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
