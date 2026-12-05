//! SHIGURE 問いバッチの決定論的並列実行（`--jobs` / `SharedControl` 伝播）。
//!
//! 責務:
//! - `--jobs 1` または問い数 1 のときは呼び出し元スレッドで逐次実行する
//! - `--jobs > 1` かつ独立な複数問いがあるとき、`std::thread::scope` と `SharedControl` により
//!   並列実行しつつ、`ResolvedShigureRequest` の入力順で結果を収集して出力バイト列を決定論的に保つ
//! - 親スレッドの `ShigureLimits` と中断・`--timeout` 状態を全ワーカースレッドへ継承する

use super::{ResolvedShigurePayload, ResolvedShigureRequest, enrich_multisource_triage_locations};
use archsig_common::control::{Checkpoint, Control};
use archsig_input::archmap::CheckedArchMap;
use archsig_input::result::Signal;
use archsig_shigure::ir::result::ShigureOutcome;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// SHIGURE 単一問いを `Control` 付きで実行し、`multisource` の出典位置を補完する。
pub(in crate::run) fn execute_single_shigure(
    req: &ResolvedShigureRequest,
    archmap: &CheckedArchMap,
    root: Option<&Path>,
    control: &Control,
    obs_pair_cap: Option<usize>,
) -> Result<ShigureOutcome, Signal> {
    crate::cli::emit_progress(&format!(
        "run: executing question `{}` ({})",
        req.parsed.id,
        req.parsed.query.kind_wire()
    ));
    let mut outcome = req.payload.execute_controlled(control, obs_pair_cap)?;
    let ms_task = match &req.payload {
        ResolvedShigurePayload::Multisource(task) => Some(task.as_ref()),
        _ => None,
    };
    enrich_multisource_triage_locations(&mut outcome, ms_task, archmap, root);
    Ok(outcome)
}

/// 独立な `ResolvedShigureRequest` 群を最大 `jobs` スレッドで実行し、入力順の結果列を返す。
pub(in crate::run) fn execute_shigure_batch(
    requests: Vec<ResolvedShigureRequest>,
    archmap: &CheckedArchMap,
    root: Option<&Path>,
    control: &Control,
    jobs: usize,
    obs_pair_cap: Option<usize>,
) -> (
    Vec<(ResolvedShigureRequest, Option<ShigureOutcome>)>,
    Option<Signal>,
) {
    if requests.is_empty() {
        return (Vec::new(), None);
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        let skipped = requests.into_iter().map(|req| (req, None)).collect();
        return (skipped, Some(sig));
    }
    if jobs <= 1 || requests.len() <= 1 {
        return execute_sequential(requests, archmap, root, control, obs_pair_cap);
    }

    let limits = archsig_shigure::limits::active_limits();
    let progress = crate::cli::progress_enabled();
    let max_file_bytes = crate::run::active_max_file_bytes();
    let verbose_backtrace = archsig_common::diagnostic::backtrace_requested();
    let shared = control.shared();
    let worker_count = jobs.min(requests.len());
    let next_idx = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<Result<ShigureOutcome, Signal>>>> =
        (0..requests.len()).map(|_| Mutex::new(None)).collect();
    let worker_panic: Mutex<Option<archsig_common::diagnostic::PanicInfo>> = Mutex::new(None);

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let worker_shared = shared.clone();
            let req_slice = requests.as_slice();
            let slot_slice = slots.as_slice();
            let next_ref = &next_idx;
            let limits_ref = &limits;
            let panic_ref = &worker_panic;
            scope.spawn(move || {
                run_worker_with_panic_capture(
                    verbose_backtrace,
                    panic_ref,
                    || next_ref.store(req_slice.len(), Ordering::Relaxed),
                    || {
                        let local_control = worker_shared.into_control();
                        crate::run::with_max_file_bytes(max_file_bytes, || {
                            crate::cli::with_progress(progress, || {
                                archsig_shigure::limits::with_active_limits(limits_ref, || {
                                    loop {
                                        if local_control.stop_reason().is_some() {
                                            break;
                                        }
                                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                                        if idx >= req_slice.len() {
                                            break;
                                        }
                                        let res = execute_single_shigure(
                                            &req_slice[idx],
                                            archmap,
                                            root,
                                            &local_control,
                                            obs_pair_cap,
                                        );
                                        *slot_slice[idx]
                                            .lock()
                                            .expect("shigure result slot mutex") = Some(res);
                                    }
                                });
                            });
                        });
                    },
                );
            });
        }
    });

    if let Some(info) = worker_panic
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
    {
        let msg = info.message.clone();
        archsig_common::diagnostic::record_last_panic(info);
        std::panic::resume_unwind(Box::new(msg));
    }

    let mut interrupted = control.stop_reason();
    let mut executed = Vec::with_capacity(requests.len());
    for (req, slot) in requests.into_iter().zip(slots) {
        match slot.into_inner().expect("shigure slot mutex") {
            Some(Ok(outcome)) => executed.push((req, Some(outcome))),
            Some(Err(sig)) => {
                interrupted = interrupted.or(Some(sig));
                executed.push((req, None));
            }
            None => {
                executed.push((req, None));
            }
        }
    }
    (executed, interrupted)
}

fn execute_sequential(
    requests: Vec<ResolvedShigureRequest>,
    archmap: &CheckedArchMap,
    root: Option<&Path>,
    control: &Control,
    obs_pair_cap: Option<usize>,
) -> (
    Vec<(ResolvedShigureRequest, Option<ShigureOutcome>)>,
    Option<Signal>,
) {
    let mut executed = Vec::with_capacity(requests.len());
    let mut interrupted_reason = None;
    for req in requests {
        if interrupted_reason.is_none()
            && let Err(reason) = control.checkpoint(Checkpoint::Work)
        {
            interrupted_reason = Some(reason);
        }
        if interrupted_reason.is_some() {
            executed.push((req, None));
        } else {
            match execute_single_shigure(&req, archmap, root, control, obs_pair_cap) {
                Ok(outcome) => executed.push((req, Some(outcome))),
                Err(sig) => {
                    interrupted_reason = Some(sig);
                    executed.push((req, None));
                }
            }
        }
    }
    (executed, interrupted_reason)
}

/// トポロジカル順の `(index, id, dependencies)` 列を SHIGURE 依存関係の深さごとの wave へ分割する。
pub(in crate::run) fn partition_shigure_waves<'a>(
    items: impl IntoIterator<Item = (usize, &'a str, &'a [String])>,
) -> Vec<Vec<usize>> {
    let entries: Vec<(usize, &'a str, &'a [String])> = items.into_iter().collect();
    let shig_ids: BTreeSet<&'a str> = entries.iter().map(|&(_, id, _)| id).collect();
    let mut depth_by_id: BTreeMap<&'a str, usize> = BTreeMap::new();
    let mut waves: Vec<Vec<usize>> = Vec::new();
    for (idx, id, deps) in entries {
        let wave = deps
            .iter()
            .filter(|d| shig_ids.contains(d.as_str()))
            .filter_map(|d| depth_by_id.get(d.as_str()).copied())
            .max()
            .map_or(0, |d| d + 1);
        depth_by_id.insert(id, wave);
        while waves.len() <= wave {
            waves.push(Vec::new());
        }
        waves[wave].push(idx);
    }
    waves
}

pub(crate) fn run_worker_with_panic_capture(
    verbose_backtrace: bool,
    worker_panic: &Mutex<Option<archsig_common::diagnostic::PanicInfo>>,
    stop_claiming: impl FnOnce(),
    work: impl FnOnce(),
) {
    let outcome =
        archsig_common::diagnostic::with_verbose_panic_backtrace(verbose_backtrace, || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(work))
        });
    if let Err(payload) = outcome {
        stop_claiming();
        let info = archsig_common::diagnostic::capture_panic_from_unwind(payload);
        let mut guard = worker_panic
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.is_none() {
            *guard = Some(info);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::run_worker_with_panic_capture;
    use archsig_common::diagnostic::{
        PanicInfo, capture_panic_from_unwind, clear_last_panic, install_panic_hook,
        record_last_panic, with_verbose_panic_backtrace,
    };
    use std::sync::Mutex;

    #[test]
    fn scoped_worker_panic_preserves_location_and_verbose_backtrace() {
        install_panic_hook();
        clear_last_panic();
        let captured = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_verbose_panic_backtrace(true, || {
                let verbose = archsig_common::diagnostic::backtrace_requested();
                let worker_panic: Mutex<Option<PanicInfo>> = Mutex::new(None);
                std::thread::scope(|scope| {
                    scope.spawn(|| {
                        run_worker_with_panic_capture(
                            verbose,
                            &worker_panic,
                            || {},
                            || panic!("scoped worker boom"),
                        );
                    });
                });
                if let Some(info) = worker_panic.into_inner().unwrap() {
                    let msg = info.message.clone();
                    record_last_panic(info);
                    std::panic::resume_unwind(Box::new(msg));
                }
            });
        }))
        .expect_err("worker panic should unwind to caller");

        let info = capture_panic_from_unwind(captured);
        assert_eq!(info.message, "scoped worker boom");
        let loc = info.location.as_deref().expect("worker panic location");
        assert!(loc.contains("parallel.rs:"), "unexpected location={loc}");
        assert!(
            info.backtrace.as_deref().is_some_and(|b| !b.is_empty()),
            "verbose worker panic must keep backtrace summary"
        );
    }
}
