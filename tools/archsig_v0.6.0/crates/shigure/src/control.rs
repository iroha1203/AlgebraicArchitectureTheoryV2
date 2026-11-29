//! SHIGURE 計算核で共有するスレッドローカル協調中断制御（`Control`）。

use crate::algebra::poly_expr::AlgebraError;
use archsig_common::control::{Checkpoint, Control, Signal};
use std::cell::RefCell;

thread_local! {
    static ACTIVE_CONTROL: RefCell<Vec<Control>> = const { RefCell::new(Vec::new()) };
}

struct ControlGuard;

impl Drop for ControlGuard {
    fn drop(&mut self) {
        ACTIVE_CONTROL.with(|stack| {
            stack.borrow_mut().pop();
        });
    }
}

/// 指定した `Control` を現在のスレッド実行スコープへ適用する。
pub fn with_active_control<T>(control: &Control, f: impl FnOnce() -> T) -> T {
    ACTIVE_CONTROL.with(|stack| {
        stack.borrow_mut().push(control.clone());
    });
    let _guard = ControlGuard;
    f()
}

/// 現在のスレッド実行スコープで協調中断（SIGINT / SIGTERM / --timeout）が発火していれば返す。
#[inline]
pub fn is_cancelled() -> Option<Signal> {
    ACTIVE_CONTROL.with(|stack| {
        stack
            .borrow()
            .last()
            .and_then(|c| c.checkpoint(Checkpoint::Work).err())
    })
}

/// 協調中断が発火していれば `AlgebraError::Cancelled` で即座に中断する。
#[inline]
pub fn check_cancelled(context: &str) -> Result<(), AlgebraError> {
    if let Some(signal) = is_cancelled() {
        return Err(AlgebraError::Cancelled {
            signal,
            detail: format!("{context} interrupted ({})", signal.wire()),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, atomic::AtomicI32};
    use std::time::Duration;

    #[test]
    fn active_control_restores_on_exit_and_panic_and_detects_signals() {
        assert_eq!(is_cancelled(), None);
        assert!(check_cancelled("idle").is_ok());

        for (raw, expected) in [(2, Signal::Int), (15, Signal::Term)] {
            let flag = Arc::new(AtomicI32::new(raw));
            let c = Control::from_signal_flag(flag, 2, 15);
            with_active_control(&c, || {
                assert_eq!(is_cancelled(), Some(expected));
                let err = check_cancelled("groebner").unwrap_err();
                assert!(
                    matches!(err, AlgebraError::Cancelled { signal, .. } if signal == expected)
                );
            });
            assert_eq!(is_cancelled(), None);
        }

        let timed = Control::unlimited().with_timeout(Duration::from_nanos(1));
        std::thread::sleep(Duration::from_millis(2));
        with_active_control(&timed, || {
            assert_eq!(is_cancelled(), Some(Signal::Timeout));
            let err = check_cancelled("syzygy").unwrap_err();
            assert!(matches!(
                err,
                AlgebraError::Cancelled {
                    signal: Signal::Timeout,
                    ..
                }
            ));
        });
        assert_eq!(is_cancelled(), None);

        let flag = Arc::new(AtomicI32::new(2));
        let panic_ctl = Control::from_signal_flag(flag, 2, 15);
        let res = std::panic::catch_unwind(|| {
            with_active_control(&panic_ctl, || panic!("unwind check"));
        });
        assert!(res.is_err());
        assert_eq!(is_cancelled(), None);
    }
}
