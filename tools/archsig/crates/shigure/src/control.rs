//! SHIGURE 計算核で共有する単一スレッドローカル実行コンテキスト（上限設定 + 協調中断制御）。

use crate::algebra::poly_expr::AlgebraError;
use crate::ir::result::SilenceReason;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_common::prime::is_prime_controlled;
use num_bigint::BigUint;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone)]
struct ShigureRunContext {
    limits: Rc<ShigureLimits>,
    control: Option<Control>,
}

thread_local! {
    static DEFAULT_LIMITS: Rc<ShigureLimits> = Rc::new(ShigureLimits::default());
    static RUN_CONTEXT: RefCell<Vec<ShigureRunContext>> = const { RefCell::new(Vec::new()) };
}

fn default_limits_rc() -> Rc<ShigureLimits> {
    DEFAULT_LIMITS.with(Rc::clone)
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
            limits: Rc::new(limits.clone()),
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
            limits: Rc::new(limits.clone()),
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
        let limits = s
            .last()
            .map(|c| Rc::clone(&c.limits))
            .unwrap_or_else(default_limits_rc);
        s.push(ShigureRunContext {
            limits,
            control: Some(control.clone()),
        });
    });
    let _guard = RunContextGuard;
    f()
}

/// 現在のスレッドに明示的な `ShigureRunContext` がバインドされているかを返す。
pub fn has_active_run_context() -> bool {
    RUN_CONTEXT.with(|stack| !stack.borrow().is_empty())
}

/// 現在のスレッド実行スコープで有効な `ShigureLimits` の共有ハンドルを取得する（400B コピー回避）。
pub fn active_limits_rc() -> Rc<ShigureLimits> {
    RUN_CONTEXT.with(|stack| {
        stack
            .borrow()
            .last()
            .map(|c| Rc::clone(&c.limits))
            .unwrap_or_else(default_limits_rc)
    })
}

/// 400 バイト構造体を複製せずに現在の `ShigureLimits` 参照へアクセスする。
/// `RefCell` 借用を解放してから `f` を呼ぶため、ネストした `with_active_limits` でも安全。
#[inline]
pub fn with_current_limits<R>(f: impl FnOnce(&ShigureLimits) -> R) -> R {
    let limits = active_limits_rc();
    f(&limits)
}

/// 400 バイト構造体を複製せずに単一の上限フィールドを取得する。
#[inline]
pub fn limit_get<T: Copy>(f: impl FnOnce(&ShigureLimits) -> T) -> T {
    with_current_limits(f)
}

/// 現在のスレッド実行スコープで有効な `ShigureLimits` を取得する（未設定時は既定値）。
pub fn active_limits() -> ShigureLimits {
    (*active_limits_rc()).clone()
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
    with_current_limits(|l| l.check_biguint_bits(n, context))?;
    match is_prime_controlled(n, &active_control(), Checkpoint::PrimeCheck) {
        Ok(prime) => Ok(prime),
        Err(signal) => Err(AlgebraError::Cancelled {
            signal,
            detail: format!(
                "{context} interrupted during prime check ({})",
                signal.wire()
            ),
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
        assert!(!has_active_run_context());
        assert_eq!(is_cancelled(), None);
    }

    #[test]
    fn with_current_limits_drops_borrow_before_nested_scope() {
        let outer = ShigureLimits {
            max_bigint_bits: 128,
            ..ShigureLimits::default()
        };
        let inner = ShigureLimits {
            max_bigint_bits: 256,
            ..ShigureLimits::default()
        };
        with_active_limits(&outer, || {
            assert!(has_active_run_context());
            with_current_limits(|o| {
                assert_eq!(o.max_bigint_bits, 128);
                with_active_limits(&inner, || {
                    assert_eq!(limit_get(|i| i.max_bigint_bits), 256);
                });
                assert_eq!(o.max_bigint_bits, 128);
            });
            assert_eq!(limit_get(|o| o.max_bigint_bits), 128);
        });
        assert!(!has_active_run_context());
    }
}
