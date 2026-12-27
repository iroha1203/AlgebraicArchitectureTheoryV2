//! 検査・要求解決・評価で共有する、注入可能な協調中断制御。

use std::sync::{
    Arc,
    atomic::{AtomicI32, Ordering},
};
#[cfg(any(test, feature = "test-support"))]
use std::{rc::Rc, sync::Mutex};

/// Timeout 記録用の予約フラグ値（OS の正のシグナル番号とは重複しない）。
pub const TIMEOUT_FLAG: i32 = -1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signal {
    Int,
    Term,
    Timeout,
}

impl Signal {
    pub fn wire(self) -> &'static str {
        match self {
            Signal::Int => "SIGINT",
            Signal::Term => "SIGTERM",
            Signal::Timeout => "timeout",
        }
    }
}

/// 原始演算または有限反復の境界。試験用 probe も同じ境界を受け取る。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checkpoint {
    Work,
    Expression,
    FiniteIteration,
    JsonParse,
    PrimeCheck,
}

/// 既存の入力エラーと協調中断を混同せずに伝播する。
#[derive(Debug)]
pub enum CheckFailure<F> {
    Input(F),
    Stopped(Signal),
}

#[cfg(any(test, feature = "test-support"))]
type Probe = Rc<Mutex<Box<dyn FnMut(Checkpoint) -> Option<Signal>>>>;

/// 最初に記録された取消を共有する。通常のcheckpointはatomicの読み取りだけを行う。
#[derive(Clone)]
pub struct Control {
    stopped: Arc<AtomicI32>,
    int: i32,
    term: i32,
    deadline: Option<std::time::Instant>,
    #[cfg(any(test, feature = "test-support"))]
    probe: Option<Probe>,
}

/// ワーカースレッド間で `Send + Sync` に共有できる中断フラグとデッドライン。
#[derive(Clone)]
pub struct SharedControl {
    stopped: Arc<AtomicI32>,
    int: i32,
    term: i32,
    deadline: Option<std::time::Instant>,
}

impl SharedControl {
    pub fn into_control(self) -> Control {
        Control {
            stopped: self.stopped,
            int: self.int,
            term: self.term,
            deadline: self.deadline,
            #[cfg(any(test, feature = "test-support"))]
            probe: None,
        }
    }
}

impl std::fmt::Debug for Control {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Control")
            .field("stopped", &self.stop_reason())
            .finish_non_exhaustive()
    }
}

/// 止めない制御。テストの既定の入力として使う。
#[cfg(any(test, feature = "test-support"))]
pub fn quiet() -> Control {
    Control::unlimited()
}

impl Default for Control {
    fn default() -> Self {
        Self::unlimited()
    }
}

impl Control {
    /// 試験用probe。通常のビルドにはcallbackもlockも含めない。
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(probe: impl FnMut(Checkpoint) -> Option<Signal> + 'static) -> Self {
        let mut control = Self::unlimited();
        control.probe = Some(Rc::new(Mutex::new(Box::new(probe))));
        control
    }

    /// CLIが最初に捕捉したsignalを保持するatomicを共有する。
    /// 呼出し側は0からint/termへの一方向のcompare_exchangeだけで更新する。
    /// OSのsignal番号はCLIから渡し、共通層はOSに依存しない。
    pub fn from_signal_flag(stopped: Arc<AtomicI32>, int: i32, term: i32) -> Self {
        assert!(
            int != 0 && term != 0 && int != term && int != TIMEOUT_FLAG && term != TIMEOUT_FLAG,
            "distinct nonzero signal codes"
        );
        Self {
            stopped,
            int,
            term,
            deadline: None,
            #[cfg(any(test, feature = "test-support"))]
            probe: None,
        }
    }

    /// 相対タイムアウト期限を設定した `Control` を返す。
    pub fn with_timeout(mut self, timeout: std::time::Duration) -> Self {
        let now = std::time::Instant::now();
        self.deadline = Some(now.checked_add(timeout).unwrap_or_else(|| {
            now.checked_add(std::time::Duration::from_secs(u64::from(u32::MAX)))
                .unwrap_or(now)
        }));
        self
    }

    /// ワーカースレッドへ渡せる `Send + Sync` ハンドルを取り出す。
    pub fn shared(&self) -> SharedControl {
        SharedControl {
            stopped: Arc::clone(&self.stopped),
            int: self.int,
            term: self.term,
            deadline: self.deadline,
        }
    }

    /// テスト用 probe が設定されているかどうかを返す。
    #[cfg(any(test, feature = "test-support"))]
    pub fn has_probe(&self) -> bool {
        self.probe.is_some()
    }

    /// 取消を観測しない内部計算用の制御。
    pub fn unlimited() -> Self {
        Self::from_signal_flag(Arc::new(AtomicI32::new(0)), 1, 2)
    }

    fn stop_reason_from_flag(&self) -> Option<Signal> {
        let value = self.stopped.load(Ordering::Relaxed);
        if value == TIMEOUT_FLAG {
            Some(Signal::Timeout)
        } else if value == self.int {
            Some(Signal::Int)
        } else if value == self.term {
            Some(Signal::Term)
        } else {
            None
        }
    }

    pub fn stop_reason(&self) -> Option<Signal> {
        // Signal carries no accompanying data; atomic coherence alone is sufficient.
        let value = self.stopped.load(Ordering::Relaxed);
        if value == TIMEOUT_FLAG {
            return Some(Signal::Timeout);
        }
        if value == self.int {
            return Some(Signal::Int);
        }
        if value == self.term {
            return Some(Signal::Term);
        }
        if value == 0
            && self
                .deadline
                .is_some_and(|deadline| std::time::Instant::now() >= deadline)
        {
            let _ = self.stopped.compare_exchange(
                0,
                TIMEOUT_FLAG,
                Ordering::Relaxed,
                Ordering::Relaxed,
            );
            return self.stop_reason_from_flag();
        }
        None
    }

    #[inline]
    pub fn checkpoint(&self, _point: Checkpoint) -> Result<(), Signal> {
        if let Some(signal) = self.stop_reason() {
            return Err(signal);
        }
        #[cfg(any(test, feature = "test-support"))]
        if let Some(probe) = &self.probe
            && let Some(signal) = (probe.lock().expect("test probe is not poisoned"))(_point)
        {
            let code = match signal {
                Signal::Int => self.int,
                Signal::Term => self.term,
                Signal::Timeout => TIMEOUT_FLAG,
            };
            let _ = self
                .stopped
                .compare_exchange(0, code, Ordering::Relaxed, Ordering::Relaxed);
            return Err(self.stop_reason_from_flag().expect("signal was recorded"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn unlimited_and_default_never_stop() {
        for control in [Control::unlimited(), Control::default()] {
            let shared = control.clone();
            for point in [
                Checkpoint::Work,
                Checkpoint::JsonParse,
                Checkpoint::Expression,
            ] {
                assert_eq!(control.checkpoint(point), Ok(()));
                assert_eq!(shared.checkpoint(point), Ok(()));
            }
            assert!(control.stop_reason().is_none());
            assert!(shared.stop_reason().is_none());
        }
    }

    #[test]
    fn atomic_signal_is_observed_by_shared_references() {
        for (code, expected) in [(2, Signal::Int), (15, Signal::Term)] {
            let flag = Arc::new(AtomicI32::new(0));
            let control = Control::from_signal_flag(flag.clone(), 2, 15);
            let shared = control.clone();
            assert_eq!(control.checkpoint(Checkpoint::Work), Ok(()));
            flag.compare_exchange(0, code, Ordering::Relaxed, Ordering::Relaxed)
                .unwrap();
            assert_eq!(control.checkpoint(Checkpoint::Work), Err(expected));
            assert_eq!(shared.stop_reason(), Some(expected));
            assert!(
                flag.compare_exchange(0, 99, Ordering::Relaxed, Ordering::Relaxed)
                    .is_err()
            );
            assert_eq!(shared.checkpoint(Checkpoint::Work), Err(expected));
        }
    }

    #[test]
    fn injected_signal_latches_and_is_shared() {
        let probes = Rc::new(Cell::new(0));
        let calls = probes.clone();
        let control = Control::new(move |_| {
            calls.set(calls.get() + 1);
            (calls.get() == 3).then_some(Signal::Term)
        });
        let shared = control.clone();
        assert_eq!(control.checkpoint(Checkpoint::Work), Ok(()));
        assert_eq!(shared.checkpoint(Checkpoint::JsonParse), Ok(()));
        assert_eq!(
            control.checkpoint(Checkpoint::Expression),
            Err(Signal::Term)
        );
        assert_eq!(shared.checkpoint(Checkpoint::PrimeCheck), Err(Signal::Term));
        assert_eq!(shared.stop_reason(), Some(Signal::Term));
        assert_eq!(probes.get(), 3, "停止後はprobeを呼ばない");
    }
}

std::thread_local! {
    static ACTIVE_LANG_CONTROL: std::cell::RefCell<Control> =
        std::cell::RefCell::new(Control::unlimited());
    static ACTIVE_LANG_MAX_BIGINT_BITS: std::cell::Cell<u64> =
        const { std::cell::Cell::new(crate::limits::DEFAULT_MAX_BIGINT_BITS) };
}

/// 言語検査（素数性検査等）で参照するスレッドローカルの `Control` と `max_bigint_bits` を一時設定する。
pub fn with_active_lang_context<T>(
    control: &Control,
    max_bigint_bits: u64,
    f: impl FnOnce() -> T,
) -> T {
    struct Guard {
        prev_control: Control,
        prev_bits: u64,
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev_ctl = std::mem::take(&mut self.prev_control);
            ACTIVE_LANG_CONTROL.with(|c| {
                *c.borrow_mut() = prev_ctl;
            });
            ACTIVE_LANG_MAX_BIGINT_BITS.with(|b| b.set(self.prev_bits));
        }
    }
    let prev_control = ACTIVE_LANG_CONTROL.with(|c| c.replace(control.clone()));
    let prev_bits = ACTIVE_LANG_MAX_BIGINT_BITS.with(|b| b.replace(max_bigint_bits));
    let _guard = Guard {
        prev_control,
        prev_bits,
    };
    f()
}

pub fn active_lang_control() -> Control {
    ACTIVE_LANG_CONTROL.with(|c| c.borrow().clone())
}

pub fn active_lang_max_bigint_bits() -> u64 {
    ACTIVE_LANG_MAX_BIGINT_BITS.with(std::cell::Cell::get)
}
