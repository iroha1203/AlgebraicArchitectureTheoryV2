//! Issue #7043 回帰テスト: `eval_pow` の `max_bigint_bits`・繰り返し二乗法・協調中断保護。

use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_common::limits::DEFAULT_MAX_BIGINT_BITS;
use archsig_eval::EvalError;
use archsig_eval::value_ops::{EvalVal, eval_pow};
use archsig_ir::{IrRat, IrValue, UndeterminedCode};
use num_bigint::{BigInt, BigUint};
use std::sync::{Arc, atomic::AtomicI32};

#[test]
fn eval_pow_rejects_huge_exponents_without_oom_or_hang() {
    let err_int = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(2))),
        100_000_000,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err_int,
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            ..
        }
    ));

    let err_lit = eval_pow(
        EvalVal::LitInt(BigInt::from(3)),
        100_000_000,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err_lit,
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            ..
        }
    ));

    let err_rat = eval_pow(
        EvalVal::Known(IrValue::Rat(
            IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap(),
        )),
        100_000_000,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err_rat,
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            ..
        }
    ));

    // (-1) / 1 の巨大指数もハングせず O(1) で評価される
    let ok_one = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(1))),
        u32::MAX,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap();
    assert_eq!(ok_one, EvalVal::Known(IrValue::Int(BigInt::from(1))));

    let ok_fp = eval_pow(
        EvalVal::Known(IrValue::Fp {
            value: BigInt::from(3),
            modulus: BigUint::from(7u32),
        }),
        u32::MAX,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap();
    assert!(matches!(ok_fp, EvalVal::Known(IrValue::Fp { .. })));
}

#[test]
fn eval_pow_honors_cooperative_cancellation() {
    let flag = Arc::new(AtomicI32::new(2));
    let cancelled = Control::from_signal_flag(flag, 2, 15);
    let err = eval_pow(
        EvalVal::Known(IrValue::Fp {
            value: BigInt::from(2),
            modulus: BigUint::from(101u32),
        }),
        99,
        DEFAULT_MAX_BIGINT_BITS,
        Some(&cancelled),
    )
    .unwrap_err();
    assert!(matches!(
        err,
        EvalError::Interrupted {
            signal: Signal::Int,
            ..
        }
    ));

    let probe_ctl = Control::new(|pt| {
        if pt == Checkpoint::Expression {
            Some(Signal::Timeout)
        } else {
            None
        }
    });
    let err2 = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(2))),
        4,
        DEFAULT_MAX_BIGINT_BITS,
        Some(&probe_ctl),
    )
    .unwrap_err();
    assert!(matches!(
        err2,
        EvalError::Interrupted {
            signal: Signal::Timeout,
            ..
        }
    ));
}
