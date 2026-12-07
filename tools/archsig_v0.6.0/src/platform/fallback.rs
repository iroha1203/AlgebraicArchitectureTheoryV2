use super::PlatformError;
use archsig_common::control::Control;
use std::io::Write;

pub(super) struct ProcessSignals;

impl ProcessSignals {
    pub(super) fn install() -> Result<Self, PlatformError> {
        Ok(ProcessSignals)
    }

    pub(super) fn control(&self) -> Control {
        Control::unlimited()
    }
}

pub(super) fn begin_delivery(_code: u8) -> Result<(), PlatformError> {
    Ok(())
}

pub(super) fn write_stdout_bytes(bytes: &[u8]) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::with_capacity(64 * 1024, std::io::stdout().lock());
    out.write_all(bytes)?;
    out.flush()
}

pub(super) fn write_stderr_bytes(bytes: &[u8]) -> std::io::Result<()> {
    let mut err = std::io::BufWriter::with_capacity(64 * 1024, std::io::stderr().lock());
    err.write_all(bytes)?;
    err.flush()
}
