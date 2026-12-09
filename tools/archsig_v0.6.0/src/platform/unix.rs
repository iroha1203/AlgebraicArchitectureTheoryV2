use super::PlatformError;
use archsig_common::control::{Control, Signal};
use std::io::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};

// -1: computation/publication, 0: delivery, positive: already captured interruption.
static DELIVERY: AtomicI32 = AtomicI32::new(-1);

pub(super) struct ProcessSignals {
    first: Arc<AtomicI32>,
    int: Arc<AtomicBool>,
    term: Arc<AtomicBool>,
}

fn unblock_sigint_sigterm() -> Result<(), PlatformError> {
    use nix::sys::signal::{SigSet, SigmaskHow, Signal as OsSignal, pthread_sigmask};
    let mut mask = SigSet::empty();
    mask.add(OsSignal::SIGINT);
    mask.add(OsSignal::SIGTERM);
    pthread_sigmask(SigmaskHow::SIG_UNBLOCK, Some(&mask), None).map_err(|err| PlatformError {
        operation: "signal_unblock",
        message: format!("cannot unblock SIGINT/SIGTERM: {err}"),
    })
}

impl ProcessSignals {
    pub(super) fn install() -> Result<Self, PlatformError> {
        use signal_hook::consts::{SIGINT, SIGTERM};
        DELIVERY.store(-1, Ordering::SeqCst);
        let int = Arc::new(AtomicBool::new(false));
        let term = Arc::new(AtomicBool::new(false));
        let first = Arc::new(AtomicI32::new(0));
        for (signal, flag) in [(SIGINT, Arc::clone(&int)), (SIGTERM, Arc::clone(&term))] {
            let seen = Arc::clone(&first);
            // SAFETY: handler は固定サイズの lock-free atomic 操作だけを行う。
            // allocation、lock、I/O を行わず、参照先は登録 closure の Arc が保持する。
            unsafe {
                signal_hook::low_level::register(signal, move || {
                    let _ = seen.compare_exchange(0, signal, Ordering::SeqCst, Ordering::SeqCst);
                    flag.store(true, Ordering::SeqCst);
                    let delivery = DELIVERY.load(Ordering::SeqCst);
                    if delivery >= 0 {
                        // SAFETY: _exit は async-signal-safe。出力公開フェーズ後のため一時ファイルは残らない。
                        nix::libc::_exit(if delivery > 0 { delivery } else { 128 + signal });
                    }
                })
            }
            .map_err(|err| PlatformError {
                operation: "signal_init",
                message: format!("cannot register signal handler ({signal}): {err}"),
            })?;
        }
        unblock_sigint_sigterm()?;
        Ok(ProcessSignals { first, int, term })
    }

    fn sync_observed(&self) {
        use signal_hook::consts::{SIGINT, SIGTERM};
        if self.first.load(Ordering::SeqCst) == 0 {
            let observed = if self.int.load(Ordering::SeqCst) {
                SIGINT
            } else if self.term.load(Ordering::SeqCst) {
                SIGTERM
            } else {
                return;
            };
            let _ = self
                .first
                .compare_exchange(0, observed, Ordering::SeqCst, Ordering::SeqCst);
        }
    }

    pub(super) fn control(&self) -> Control {
        self.sync_observed();
        Control::from_signal_flag(
            Arc::clone(&self.first),
            signal_hook::consts::SIGINT,
            signal_hook::consts::SIGTERM,
        )
    }
}

pub(super) fn begin_delivery(code: u8) -> Result<(), PlatformError> {
    DELIVERY.store(
        if matches!(code, 124 | 130 | 143) {
            i32::from(code)
        } else {
            0
        },
        Ordering::SeqCst,
    );
    unblock_sigint_sigterm()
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

pub(super) fn send_signal(pid: u32, signal: Signal) -> Result<(), PlatformError> {
    use nix::sys::signal::{Signal as OsSignal, kill};
    use nix::unistd::Pid;
    let raw = i32::try_from(pid).map_err(|_| PlatformError {
        operation: "signal_send",
        message: format!("pid {pid} out of range"),
    })?;
    let os_sig = match signal {
        Signal::Int => OsSignal::SIGINT,
        Signal::Term => OsSignal::SIGTERM,
        Signal::Timeout => {
            return Err(PlatformError {
                operation: "signal_send",
                message: "timeout is an internal deadline signal, not an OS signal".to_owned(),
            });
        }
    };
    kill(Pid::from_raw(raw), os_sig).map_err(|err| PlatformError {
        operation: "signal_send",
        message: err.to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_common::control::Checkpoint;

    fn isolated_signal_test(name: &str) -> Result<bool, String> {
        if std::env::var("ARCHSIG_TEST_SIGNAL_CASE").as_deref() == Ok(name) {
            return Ok(true);
        }
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        let output = std::process::Command::new(exe)
            .args([
                "--exact",
                &format!("platform::unix::tests::{name}"),
                "--test-threads=1",
            ])
            .env("ARCHSIG_TEST_SIGNAL_CASE", name)
            .output()
            .map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "{name}: {}\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        Ok(false)
    }

    #[test]
    fn observed_first_signal_survives_a_later_signal() {
        for (first_signal, later_signal, expected) in [
            (
                signal_hook::consts::SIGTERM,
                signal_hook::consts::SIGINT,
                Signal::Term,
            ),
            (
                signal_hook::consts::SIGINT,
                signal_hook::consts::SIGTERM,
                Signal::Int,
            ),
        ] {
            let signals = ProcessSignals {
                first: Arc::new(AtomicI32::new(0)),
                int: Arc::new(AtomicBool::new(first_signal == signal_hook::consts::SIGINT)),
                term: Arc::new(AtomicBool::new(
                    first_signal == signal_hook::consts::SIGTERM,
                )),
            };
            let control = signals.control();
            assert_eq!(control.checkpoint(Checkpoint::Work), Err(expected));
            if later_signal == signal_hook::consts::SIGINT {
                signals.int.store(true, Ordering::SeqCst);
            } else {
                signals.term.store(true, Ordering::SeqCst);
            }
            let _ =
                signals
                    .first
                    .compare_exchange(0, later_signal, Ordering::SeqCst, Ordering::SeqCst);
            assert_eq!(control.stop_reason(), Some(expected));
        }
    }

    #[test]
    fn sigint_and_sigterm_reach_control_and_keep_first_order() -> Result<(), String> {
        if !isolated_signal_test("sigint_and_sigterm_reach_control_and_keep_first_order")? {
            return Ok(());
        }
        let signals = ProcessSignals::install().map_err(|e| e.to_string())?;
        let control = signals.control();
        signal_hook::low_level::raise(signal_hook::consts::SIGTERM).map_err(|e| e.to_string())?;
        signal_hook::low_level::raise(signal_hook::consts::SIGINT).map_err(|e| e.to_string())?;
        assert_eq!(control.checkpoint(Checkpoint::Work), Err(Signal::Term));
        Ok(())
    }
}
