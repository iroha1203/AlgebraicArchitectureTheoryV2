//! OS 固有操作（シグナル捕捉・配送制御・標準入出力書込）の境界層。

#[cfg(not(unix))]
mod fallback;
#[cfg(unix)]
mod unix;

#[cfg(not(unix))]
use fallback as imp;
#[cfg(unix)]
use unix as imp;

use archsig_common::control::Control;
#[cfg(unix)]
use archsig_common::control::Signal;
use std::fmt;
use std::io::Write;

/// プラットフォーム層で発生した構造化エラー。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlatformError {
    pub operation: &'static str,
    pub message: String,
}

impl fmt::Display for PlatformError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.operation, self.message)
    }
}

impl std::error::Error for PlatformError {}

/// プロセス単位のシグナル捕捉・配送制御。
pub struct ProcessSignals(imp::ProcessSignals);

impl ProcessSignals {
    /// SIGINT / SIGTERM ハンドラを登録する。失敗時はパニックせず `PlatformError` を返す。
    pub fn install() -> Result<Self, PlatformError> {
        imp::ProcessSignals::install().map(Self)
    }

    /// 計算中の協調中断チェック用 `Control` を生成する。
    pub fn control(&self) -> Control {
        self.0.control()
    }

    /// 出力配送フェーズ開始を宣言し、シグナル配送用の即時終了設定とマスク解除を行う。
    pub fn begin_delivery(exit_code: u8) -> Result<(), PlatformError> {
        imp::begin_delivery(exit_code)
    }
}

/// stdout へバイト列を書き出してフラッシュする。
pub fn write_stdout_bytes(bytes: &[u8]) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::with_capacity(64 * 1024, std::io::stdout().lock());
    out.write_all(bytes)?;
    out.flush()
}

/// stderr へバイト列を書き出してフラッシュする。
pub fn write_stderr_bytes(bytes: &[u8]) -> std::io::Result<()> {
    let mut err = std::io::BufWriter::with_capacity(64 * 1024, std::io::stderr().lock());
    err.write_all(bytes)?;
    err.flush()
}

#[doc(hidden)]
#[cfg(unix)]
pub fn send_signal(pid: u32, signal: Signal) -> Result<(), PlatformError> {
    imp::send_signal(pid, signal)
}
