//! `archsig-tla` 結合テスト用ワークスペース構築・実行ヘルパ。

use archsig_common::control::Control;
use archsig_ir::{
    EvidenceDoc, IrError, ResponseEnvelope, SourceFreshness, UnifiedIr, lower_bundle,
};
use archsig_lang::check::load_workspace;
use archsig_lang::error::LangExitKind;
use archsig_tla::{
    IntBound, TlaExportCtx, TlaExportRequest, TlaIngestRequest, TlaOutOptions, run_tla_export,
};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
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
            "archsig_tla_test_{tag}_{}_{}",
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

    pub fn ws_path(&self) -> PathBuf {
        self.root.join("archsig.workspace")
    }

    pub fn map_path(&self) -> PathBuf {
        self.root.join("maps/m.archmap")
    }

    pub fn state_dir(&self) -> PathBuf {
        self.root.join(".archsig/state")
    }
}

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

pub fn write_standard_ws(
    ws: &TempWs,
    schema_body: &str,
    law_body: &str,
    map_body: &str,
) -> TRes<()> {
    ws.write("src/seed.rs", "fn seed() {}\n")?;
    ws.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws.write("schemas/s.atoms", schema_body)?;
    ws.write("laws/l.law", law_body)?;
    ws.write("maps/m.archmap", map_body)?;
    Ok(())
}

pub fn load_ir(ws: &TempWs) -> TRes<UnifiedIr> {
    let checked = load_workspace(&ws.ws_path())?;
    Ok(lower_bundle(&checked, Some(&ws.root))?)
}

pub fn default_export_req(
    law_module: &str,
    out_dir: PathBuf,
    bounds: &[(&str, i64, i64)],
    params: &[(&str, i64, i64)],
) -> TlaExportRequest {
    let mut bmap = BTreeMap::new();
    for (k, min, max) in bounds {
        bmap.insert(
            (*k).to_owned(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }
    let mut pmap = BTreeMap::new();
    for (k, min, max) in params {
        pmap.insert(
            (*k).to_owned(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }
    TlaExportRequest {
        law_module: law_module.to_owned(),
        snapshot: None,
        subject: None,
        on_handle: None,
        module: None,
        bounds: bmap,
        param_bounds: pmap,
        check_deadlock: false,
        out_dir,
        out_opts: TlaOutOptions {
            create_parents: true,
            overwrite: false,
            no_fsync: true,
        },
    }
}

pub fn exec_export(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &TlaExportRequest,
) -> TRes<(ResponseEnvelope, EvidenceDoc)> {
    let ctrl = Control::unlimited();
    Ok(run_tla_export(
        TlaExportCtx {
            ir,
            state_dir,
            control: &ctrl,
            source_freshness: SourceFreshness::Fresh,
        },
        req,
    )?)
}

pub fn base_ingest_req(
    ws: &TempWs,
    out_dir: &Path,
    log_path: PathBuf,
    snap_id: Option<&str>,
) -> TlaIngestRequest {
    TlaIngestRequest {
        mapping_path: out_dir.join("tla-mapping.json"),
        tlc_log_path: log_path,
        map_path: ws.map_path(),
        workspace_path: Some(ws.ws_path()),
        root_dir: Some(ws.root.clone()),
        state_dir: Some(ws.state_dir()),
        snapshot_id: snap_id.map(str::to_owned),
        record_entity: None,
        record_subject: None,
        out_opts: TlaOutOptions {
            create_parents: true,
            overwrite: true,
            no_fsync: true,
        },
        max_file_bytes: 0,
        source_freshness: SourceFreshness::Fresh,
    }
}

pub fn assert_exit_err<T>(res: Result<T, IrError>, expected_exit: i32, ctx: &str) -> TRes<IrError> {
    match res {
        Ok(_) => Err(format!("{ctx}: expected error exit {expected_exit}, got Ok").into()),
        Err(err) => {
            let code = match err.exit {
                LangExitKind::Refuted => 1,
                LangExitKind::Usage => 64,
                LangExitKind::Invalid => 65,
                LangExitKind::Unsupported => 69,
                LangExitKind::Error => 70,
            };
            if code != expected_exit {
                return Err(
                    format!("{ctx}: expected exit {expected_exit}, got {code} ({err})").into(),
                );
            }
            Ok(err)
        }
    }
}
