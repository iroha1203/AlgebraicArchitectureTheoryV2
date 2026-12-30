//! 決定論的インデックス順序を維持する共有並列ワーカープール。

use archsig_common::control::Control;
use archsig_shigure::limits::ShigureLimits;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// `items` の各要素を最大 `jobs` スレッドで並列評価し、入力と同じインデックス順で結果を返す。
/// ワーカーがパニックした要素は `on_panic()` で代替される。
pub(crate) fn run_parallel_indexed<T, R, F, P>(
    items: &[T],
    jobs: usize,
    control: &Control,
    f: F,
    on_panic: P,
) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &T, &Control) -> R + Sync,
    P: Fn() -> R,
{
    if items.is_empty() {
        return Vec::new();
    }
    if jobs <= 1 || items.len() <= 1 {
        return items
            .iter()
            .enumerate()
            .map(|(idx, item)| f(idx, item, control))
            .collect();
    }
    let worker_count = jobs.min(items.len());
    let shared_ctrl = control.shared();
    let next_idx = AtomicUsize::new(0);
    let results_buf: Vec<Mutex<Option<R>>> = (0..items.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let worker_shared = shared_ctrl.clone();
            let next_ref = &next_idx;
            let out_ref = &results_buf;
            let f_ref = &f;
            scope.spawn(move || {
                let worker_ctrl = worker_shared.into_control();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(idx) else {
                        break;
                    };
                    let res = f_ref(idx, item, &worker_ctrl);
                    if let Ok(mut slot) = out_ref[idx].lock() {
                        *slot = Some(res);
                    }
                }
            });
        }
    });
    results_buf
        .into_iter()
        .map(|cell| cell.into_inner().ok().flatten().unwrap_or_else(&on_panic))
        .collect()
}

/// 各ワーカースレッドの入口で SHIGURE コンテキスト（`limits` + `worker_ctrl`）を束縛する並列ワーカープール。
pub(crate) fn run_parallel_indexed_with_shigure_context<T, R, F, P>(
    items: &[T],
    jobs: usize,
    limits: &ShigureLimits,
    control: &Control,
    f: F,
    on_panic: P,
) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &T, &Control) -> R + Sync,
    P: Fn() -> R,
{
    if items.is_empty() {
        return Vec::new();
    }
    if jobs <= 1 || items.len() <= 1 {
        return items
            .iter()
            .enumerate()
            .map(|(idx, item)| f(idx, item, control))
            .collect();
    }
    let worker_count = jobs.min(items.len());
    let shared_ctrl = control.shared();
    let next_idx = AtomicUsize::new(0);
    let results_buf: Vec<Mutex<Option<R>>> = (0..items.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let worker_shared = shared_ctrl.clone();
            let next_ref = &next_idx;
            let out_ref = &results_buf;
            let f_ref = &f;
            scope.spawn(move || {
                let worker_ctrl = worker_shared.into_control();
                archsig_shigure::control::run_with_context(limits, &worker_ctrl, || {
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(idx) else {
                            break;
                        };
                        let res = f_ref(idx, item, &worker_ctrl);
                        if let Ok(mut slot) = out_ref[idx].lock() {
                            *slot = Some(res);
                        }
                    }
                });
            });
        }
    });
    results_buf
        .into_iter()
        .map(|cell| cell.into_inner().ok().flatten().unwrap_or_else(&on_panic))
        .collect()
}
