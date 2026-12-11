use super::PlatformError;
use archsig_common::control::Control;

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
