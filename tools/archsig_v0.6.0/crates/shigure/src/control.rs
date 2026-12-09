//! SHIGURE 計算核で共有する単一スレッドローカル実行コンテキスト（上限設定 + 協調中断制御）。

use crate::algebra::poly_expr::AlgebraError;
use crate::ir::result::SilenceReason;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use archsig_common::control::{CheckFailure, Checkpoint, Control, Signal};
use archsig_common::issue::Issue;
use archsig_common::prime::is_prime_controlled;
use num_bigint::BigUint;
use std::cell::RefCell;

#[derive(Clone, Default)]
struct ShigureRunContext {
    limits: ShigureLimits,
    control: Option<Control>,
}

thread_local! {
    static RUN_CONTEXT: RefCell<Vec<ShigureRunContext>> = const { RefCell::new(Vec::new()) };
}

struct RunContextGuard;

impl Drop for RunContextGuard {
    fn drop(&mut self) {
        RUN_CONTEXT.with(|stack| {
            stack.borrow_mut().pop();
        });
    }
}

/// 指定した `ShigureLimits` と `Control` の両方を単一の TLS スコープへ設定して実行する。
pub fn run_with_context<T>(limits: &ShigureLimits, control: &Control, f: impl FnOnce() -> T) -> T {
    RUN_CONTEXT.with(|stack| {
        stack.borrow_mut().push(ShigureRunContext {
            limits: limits.clone(),
            control: Some(control.clone()),
        });
    });
    let _guard = RunContextGuard;
    f()
}

/// 指定した `ShigureLimits` のみを現在のスレッド実行スコープへ上書き適用する（既存の `Control` は維持）。
pub fn with_active_limits<T>(limits: &ShigureLimits, f: impl FnOnce() -> T) -> T {
    RUN_CONTEXT.with(|stack| {
        let mut s = stack.borrow_mut();
        let control = s.last().and_then(|c| c.control.clone());
        s.push(ShigureRunContext {
            limits: limits.clone(),
            control,
        });
    });
    let _guard = RunContextGuard;
    f()
}

/// 指定した `Control` のみを現在のスレッド実行スコープへ上書き適用する（既存の `ShigureLimits` は維持）。
pub fn with_active_control<T>(control: &Control, f: impl FnOnce() -> T) -> T {
    RUN_CONTEXT.with(|stack| {
        let mut s = stack.borrow_mut();
        let limits = s.last().map(|c| c.limits.clone()).unwrap_or_default();
        s.push(ShigureRunContext {
            limits,
            control: Some(control.clone()),
        });
    });
    let _guard = RunContextGuard;
    f()
}

/// 現在のスレッド実行スコープで有効な `ShigureLimits` を取得する（未設定時は既定値）。
pub fn active_limits() -> ShigureLimits {
    RUN_CONTEXT.with(|stack| {
        stack
            .borrow()
            .last()
            .map(|c| c.limits.clone())
            .unwrap_or_default()
    })
}

/// 現在のスレッド実行スコープで有効な `Control` を取得する（未設定時は `Control::unlimited()`）。
pub fn active_control() -> Control {
    RUN_CONTEXT.with(|stack| {
        stack
            .borrow()
            .last()
            .and_then(|c| c.control.clone())
            .unwrap_or_else(Control::unlimited)
    })
}

/// 協調中断が記録されていれば統一の `SilenceReason`（`"cancelled:<signal>"`）で即座に中断する。
#[inline]
pub fn check_cancelled_silence(context: &str) -> Result<(), SilenceReason> {
    if let Some(signal) = is_cancelled() {
        return Err(SilenceReason::cancelled(
            signal,
            format!("{context} interrupted ({})", signal.wire()),
        ));
    }
    Ok(())
}

/// ビット長上限（`max_bigint_bits`）および協調中断制御を伴って素数性を判定する。
pub fn is_prime_checked(n: &BigUint, context: &str) -> Result<bool, AlgebraError> {
    check_cancelled(context)?;
    active_limits().check_biguint_bits(n, context)?;
    match is_prime_controlled::<CheckFailure<Box<Issue>>>(
        n,
        &active_control(),
        Checkpoint::PrimeCheck,
    ) {
        Ok(prime) => Ok(prime),
        Err(CheckFailure::Stopped(signal)) => Err(AlgebraError::Cancelled {
            signal,
            detail: format!(
                "{context} interrupted during prime check ({})",
                signal.wire()
            ),
        }),
        Err(CheckFailure::Input(issue)) => Err(AlgebraError::OutOfScope {
            detail: format!("{context}: prime check failed: {}", issue.message),
        }),
    }
}

/// 現在のスレッド実行スコープで協調中断（SIGINT / SIGTERM / --timeout）が発火していれば返す。
#[inline]
pub fn is_cancelled() -> Option<Signal> {
    RUN_CONTEXT.with(|stack| {
        stack
            .borrow()
            .last()
            .and_then(|c| c.control.as_ref())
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

    #[test]
    fn run_with_context_binds_both_limits_and_control_atomically() {
        let custom = ShigureLimits {
            max_bigint_bits: 64,
            ..ShigureLimits::default()
        };
        let flag = Arc::new(AtomicI32::new(2));
        let ctl = Control::from_signal_flag(flag, 2, 15);
        run_with_context(&custom, &ctl, || {
            assert_eq!(active_limits().max_bigint_bits, 64);
            assert_eq!(is_cancelled(), Some(Signal::Int));
        });
        assert_eq!(active_limits(), ShigureLimits::default());
        assert_eq!(is_cancelled(), None);
    }
}
