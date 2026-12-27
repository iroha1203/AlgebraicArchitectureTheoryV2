//! Fp の法の素数性。Baillie–PSW(強い底2の Miller–Rabin と強い Lucas 検定)で判定する。
//! 2^64 未満では反例がないことが確かめられている。

use crate::control::{Checkpoint, Control, Signal};
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub fn is_prime(n: &BigUint) -> bool {
    is_prime_controlled(n, &Control::unlimited(), Checkpoint::PrimeCheck)
        .expect("通常の素数性検査は中断しない")
}

/// 型検査と同じ制御で、crate 所有の反復と原始演算の前後を確認する。
pub fn is_prime_controlled(
    n: &BigUint,
    control: &Control,
    point: Checkpoint,
) -> Result<bool, Signal> {
    control.checkpoint(point)?;
    let two = BigUint::from(2u32);
    if *n < two {
        return finish_decision(false, control, point);
    }
    for p in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        control.checkpoint(point)?;
        let p = BigUint::from(p);
        if *n == p {
            return finish_decision(true, control, point);
        }
        if (n % &p).is_zero() {
            return finish_decision(false, control, point);
        }
        control.checkpoint(point)?;
    }
    if !strong_fermat_base2(n, control, point)? {
        return finish_decision(false, control, point);
    }
    let prime = strong_lucas(n, control, point)?;
    finish_decision(prime, control, point)
}

/// false は素数性全体の棄却が完了した場合だけ渡す。取消は判定より優先する。
fn finish_decision(prime: bool, control: &Control, point: Checkpoint) -> Result<bool, Signal> {
    control.checkpoint(point).map(|()| prime)
}

fn modpow_controlled(
    base: &BigUint,
    exp: &BigUint,
    modulus: &BigUint,
    control: &Control,
    point: Checkpoint,
) -> Result<BigUint, Signal> {
    let mut result = BigUint::one();
    let mut cur = base % modulus;
    let bits = exp.bits();
    for bit_idx in 0..bits {
        control.checkpoint(point)?;
        if exp.bit(bit_idx) {
            result = (&result * &cur) % modulus;
        }
        cur = (&cur * &cur) % modulus;
    }
    control.checkpoint(point)?;
    Ok(result)
}

fn strong_fermat_base2(n: &BigUint, control: &Control, point: Checkpoint) -> Result<bool, Signal> {
    control.checkpoint(point)?;
    let one = BigUint::one();
    let n1 = n - &one;
    let s = n1.trailing_zeros().unwrap_or(0);
    let d = &n1 >> s;
    let mut x = modpow_controlled(&BigUint::from(2u32), &d, n, control, point)?;
    if x == one || x == n1 {
        // Passing this test leaves the Lucas test unexamined.
        control.checkpoint(point)?;
        return Ok(true);
    }
    if s <= 1 {
        return finish_decision(false, control, point);
    }
    control.checkpoint(point)?;
    for i in 1..s {
        control.checkpoint(point)?;
        x = (&x * &x) % n;
        if x == n1 {
            control.checkpoint(point)?;
            return Ok(true);
        }
        if i + 1 == s {
            return finish_decision(false, control, point);
        }
        control.checkpoint(point)?;
    }
    unreachable!("少なくとも一度の反復が最終判定を返す")
}

fn jacobi(a: &BigInt, n: &BigInt, control: &Control, point: Checkpoint) -> Result<i32, Signal> {
    control.checkpoint(point)?;
    let mut a = a.mod_floor(n);
    let mut n = n.clone();
    let mut result = 1;
    let three = BigInt::from(3);
    let five = BigInt::from(5);
    let eight = BigInt::from(8);
    let four = BigInt::from(4);
    if a.is_zero() {
        return control
            .checkpoint(point)
            .map(|()| if n.is_one() { result } else { 0 });
    }
    control.checkpoint(point)?;
    while !a.is_zero() {
        control.checkpoint(point)?;
        while a.is_even() {
            control.checkpoint(point)?;
            a >>= 1;
            let r = n.mod_floor(&eight);
            if r == three || r == five {
                result = -result;
            }
            control.checkpoint(point)?;
        }
        std::mem::swap(&mut a, &mut n);
        if a.mod_floor(&four) == three && n.mod_floor(&four) == three {
            result = -result;
        }
        a = a.mod_floor(&n);
        if a.is_zero() {
            return control
                .checkpoint(point)
                .map(|()| if n.is_one() { result } else { 0 });
        }
        control.checkpoint(point)?;
    }
    control
        .checkpoint(point)
        .map(|()| if n.is_one() { result } else { 0 })
}

fn strong_lucas(n: &BigUint, control: &Control, point: Checkpoint) -> Result<bool, Signal> {
    control.checkpoint(point)?;
    let root = n.sqrt();
    if &root * &root == *n {
        return finish_decision(false, control, point);
    }
    control.checkpoint(point)?;
    let nn = BigInt::from_biguint(Sign::Plus, n.clone());
    let mut d = BigInt::from(5);
    loop {
        control.checkpoint(point)?;
        match jacobi(&d, &nn, control, point)? {
            -1 => {
                control.checkpoint(point)?;
                break;
            }
            0 if d.abs() != nn => return finish_decision(false, control, point),
            _ => {}
        }
        d = if d.is_positive() {
            -(d + BigInt::from(2))
        } else {
            -(d - BigInt::from(2))
        };
        control.checkpoint(point)?;
    }
    let p = BigInt::one();
    let q: BigInt = (BigInt::one() - &d) / BigInt::from(4);
    let modn = |x: BigInt| x.mod_floor(&nn);
    let half = |x: BigInt| {
        let x = x.mod_floor(&nn);
        if x.is_odd() { (x + &nn) / 2 } else { x / 2 }
    };
    let n1 = n + BigUint::one();
    let s = n1.trailing_zeros().unwrap_or(0);
    let k = &n1 >> s;
    let bits = k.bits();
    let mut u = BigInt::one();
    let mut v = p.clone();
    let mut qk = modn(q.clone());
    control.checkpoint(point)?;
    for i in (0..bits.saturating_sub(1)).rev() {
        control.checkpoint(point)?;
        u = modn(&u * &v);
        v = modn(&v * &v - 2 * &qk);
        qk = modn(&qk * &qk);
        if k.bit(i) {
            let nu = half(&p * &u + &v);
            let nv = half(&d * &u + &p * &v);
            u = nu;
            v = nv;
            qk = modn(&qk * &q);
        }
        if i == 0 && s <= 1 {
            // With no remaining squarings, this bit completes the whole test.
            return finish_decision(u.is_zero() || v.is_zero(), control, point);
        }
        control.checkpoint(point)?;
    }
    if u.is_zero() || v.is_zero() {
        return finish_decision(true, control, point);
    }
    for i in 1..s.to_u64().unwrap_or(0) {
        control.checkpoint(point)?;
        v = modn(&v * &v - 2 * &qk);
        qk = modn(&qk * &qk);
        if v.is_zero() {
            return finish_decision(true, control, point);
        }
        if i + 1 == s {
            return finish_decision(false, control, point);
        }
        control.checkpoint(point)?;
    }
    finish_decision(false, control, point)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn large_known_values() {
        let m127 = (BigUint::one() << 127u32) - BigUint::one();
        assert!(is_prime(&m127));
        assert!(!is_prime(&(&m127 * BigUint::from(3u32))));
        // 強い底2の擬素数(2047 = 23·89、3215031751)は Lucas 側で落ちる。
        assert!(!is_prime(&BigUint::from(2047u32)));
        assert!(!is_prime(&BigUint::from(3_215_031_751u64)));
    }
}

#[cfg(test)]
mod controlled_tests {
    use super::*;
    use crate::control::Signal;
    use std::{cell::Cell, rc::Rc};

    const POINT: Checkpoint = Checkpoint::PrimeCheck;

    fn probe(at: usize) -> (Control, Rc<Cell<usize>>) {
        let visits = Rc::new(Cell::new(0));
        let seen = visits.clone();
        let control = Control::new(move |point| {
            assert_eq!(point, POINT);
            seen.set(seen.get() + 1);
            (seen.get() == at).then_some(Signal::Int)
        });
        (control, visits)
    }

    fn accepted_stage(stage: usize, control: &Control) -> Result<bool, Signal> {
        match stage {
            0 => is_prime_controlled(&101u32.into(), control, POINT),
            1 => strong_fermat_base2(&101u32.into(), control, POINT),
            2 => jacobi(&5.into(), &101.into(), control, POINT).map(|_| true),
            3 => strong_lucas(&101u32.into(), control, POINT),
            4 => strong_lucas(&127u32.into(), control, POINT),
            _ => unreachable!(),
        }
    }

    #[test]
    fn small_values_preserve_the_existing_primality_decisions() {
        for n in [
            0u32, 1, 2, 3, 4, 47, 49, 53, 65, 91, 97, 101, 121, 143, 169, 221, 257,
        ] {
            // An independent small trial-division oracle; no large-number fixture.
            let expected = n >= 2 && !(2..n).any(|factor| n % factor == 0);
            assert_eq!(is_prime(&n.into()), expected, "{n}");
            assert_eq!(
                is_prime_controlled(&n.into(), &Control::unlimited(), POINT).unwrap(),
                expected,
                "{n}",
            );
        }
    }

    #[test]
    fn prime_internal_iteration_stops_keep_the_shared_reason() {
        // 101 traverses the small-prime loop, Fermat squaring, Jacobi's
        // nested loops, Selfridge search and Lucas bits. 127 additionally
        // traverses Lucas's final squaring loop (127 + 1 has seven factors 2).
        for stage in 0..5 {
            let (baseline, total) = probe(usize::MAX);
            assert!(accepted_stage(stage, &baseline).unwrap());
            assert!(total.get() > 2, "stage {stage}");
            for at in 1..=total.get() {
                let (control, seen) = probe(at);
                let error = accepted_stage(stage, &control).unwrap_err();
                assert_eq!(seen.get(), at, "stage {stage} at {at}");
                assert_eq!(error, Signal::Int);
                assert_eq!(control.stop_reason(), Some(Signal::Int));
            }
        }
    }

    fn rejected_stage(stage: usize, control: &Control) -> Result<bool, Signal> {
        match stage {
            0 => is_prime_controlled(&49u32.into(), control, POINT),
            1 => strong_fermat_base2(&65u32.into(), control, POINT),
            2 => strong_lucas(&9u32.into(), control, POINT),
            3 => strong_lucas(&35u32.into(), control, POINT),
            4 => strong_lucas(&77u32.into(), control, POINT),
            5 => strong_lucas(&143u32.into(), control, POINT),
            6 => jacobi(&5.into(), &15.into(), control, POINT).map(|symbol| symbol != 0),
            _ => unreachable!(),
        }
    }

    #[test]
    fn completed_composite_rejections_yield_to_a_stop_at_terminal_checks() {
        // Distinct terminal rejections: divisor, Fermat exhaustion, square,
        // Jacobi zero, final Lucas bit, and final Lucas squaring.
        for stage in 0..7 {
            let (baseline, total) = probe(usize::MAX);
            assert!(!rejected_stage(stage, &baseline).unwrap(), "stage {stage}");
            let (control, seen) = probe(total.get());
            let result = rejected_stage(stage, &control);
            assert_eq!(seen.get(), total.get());
            assert_eq!(result, Err(Signal::Int));
            assert_eq!(control.stop_reason(), Some(Signal::Int));
            // An unexamined stage never inherits a later composite answer.
            let (control, _) = probe(1);
            assert!(rejected_stage(stage, &control).is_err());
        }
    }

    #[test]
    fn jacobi_zero_equal_to_the_modulus_does_not_become_a_composite_answer() {
        let (baseline, total) = probe(usize::MAX);
        assert_eq!(jacobi(&5.into(), &5.into(), &baseline, POINT).unwrap(), 0);
        let (control, _) = probe(total.get());
        let result = jacobi(&5.into(), &5.into(), &control, POINT);
        assert_eq!(result, Err(Signal::Int));
        // A genuinely composite Selfridge result passing its zero through
        // the enclosing loop still reports a stop observed on the way.
        let (baseline, total) = probe(usize::MAX);
        assert!(!strong_lucas(&35u32.into(), &baseline, POINT).unwrap());
        for at in total.get() - 1..=total.get() {
            let (control, _) = probe(at);
            assert_eq!(
                strong_lucas(&35u32.into(), &control, POINT),
                Err(Signal::Int)
            );
            assert_eq!(control.stop_reason(), Some(Signal::Int));
        }
    }
}
