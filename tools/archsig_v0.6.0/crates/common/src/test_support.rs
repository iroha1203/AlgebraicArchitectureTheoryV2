//! ワークスペース内の単体・結合テストで共有する一時ディレクトリ (`TempDir`) ハーネス。

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

/// テスト終了時に自動削除される一意な一時ディレクトリ。
pub struct TempDir {
    pub path: PathBuf,
}

impl TempDir {
    /// 一時ディレクトリを作成し、失敗時は panic する。
    pub fn new(prefix: &str) -> Self {
        Self::try_new(prefix).expect("create shared TempDir")
    }

    /// 一時ディレクトリを作成する。
    pub fn try_new(prefix: &str) -> std::io::Result<Self> {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "archsig_{prefix}_{}_{}_{}",
            std::process::id(),
            seq,
            nanos
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self { path: dir })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn write(&self, rel: &str, content: &str) -> PathBuf {
        self.try_write(rel, content)
            .expect("write file inside TempDir")
    }

    pub fn try_write(&self, rel: &str, content: &str) -> std::io::Result<PathBuf> {
        let p = self.path.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, content)?;
        Ok(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// テスト用の一時ワークスペース（`TempDir` の RAII ラッパ＋標準ファイル配置）。
pub struct TempWs {
    _dir: TempDir,
    pub root: PathBuf,
}

impl TempWs {
    pub fn new(prefix: &str) -> std::io::Result<Self> {
        let dir = TempDir::try_new(prefix)?;
        let root = dir.path.clone();
        Ok(Self { _dir: dir, root })
    }

    pub fn write(&self, rel: &str, content: &str) -> std::io::Result<PathBuf> {
        self._dir.try_write(rel, content)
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

    pub fn setup_ws(&self, schema: &str, law: &str, map: &str) -> std::io::Result<()> {
        self.setup_ws_extra(schema, law, map, "")
    }

    pub fn setup_ws_extra(
        &self,
        schema: &str,
        law: &str,
        map: &str,
        extra_ws: &str,
    ) -> std::io::Result<()> {
        self.write(
            "archsig.workspace",
            &format!(
                "workspace TestWs {{\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n{extra_ws}}}\n"
            ),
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
