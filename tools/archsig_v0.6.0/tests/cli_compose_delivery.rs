//! composeの取消と、同じ配送経路の既存データ保護。
use crate::common;
use archsig::run::{CheckArgs, Io, RunArgs, Signals, run_requests};
use archsig_common::control::{Checkpoint, Control};
use archsig_computation::observed::evaluate_observed_bytes;
use archsig_input::{
    input::InputSources,
    result::{Signal, Status},
};
use common::cli::*;
use std::{
    cell::Cell,
    path::{Path, PathBuf},
    rc::Rc,
};
const D: &[u8] = include_bytes!("fixtures/reservations.atoms.json");
const L: &[u8] = include_bytes!("fixtures/public-compose.law");
const A: &[u8] = include_bytes!("fixtures/configuration-operation.archmap.json");
const ASKS: [&str; 3] = [
    "m=map(Reservations.Migration,on=@v/m,reading=Reservations)",
    "n=map(Reservations.Migration,on=@v/n,reading=Reservations)",
    "c=compose($m.operation,then=$n.operation)",
];
fn setup(name: &str) -> (PathBuf, RunArgs) {
    let dir = workdir(name);
    for (name, bytes) in [("d.json", D), ("l.law", L), ("a.json", A)] {
        std::fs::write(dir.join(name), bytes).unwrap();
    }
    let args = RunArgs {
        inputs: CheckArgs {
            atom_definitions: vec![dir.join("d.json")],
            law: dir.join("l.law"),
            archmap: Some(dir.join("a.json")),
            out: Some(dir.join("out")),
        },
        asks: ASKS.iter().map(|s| (*s).into()).collect(),
        reuse: None,
        root: None,
    };
    (dir, args)
}
#[derive(Default)]
struct Finalize(usize);
impl Signals for Finalize {
    fn freeze(&mut self) -> Option<Signal> {
        self.0 += 1;
        None
    }
}
#[derive(Default)]
struct Files {
    created: Vec<PathBuf>,
    removed: Vec<PathBuf>,
    writes: usize,
    fail_write: bool,
    race: bool,
}
impl Io for Files {
    fn create_dir(&mut self, p: &Path) -> std::io::Result<()> {
        std::fs::create_dir(p)?;
        self.created.push(p.into());
        Ok(())
    }
    fn write(&mut self, p: &Path, bytes: &[u8]) -> std::io::Result<()> {
        self.writes += 1;
        if self.fail_write && self.writes == 2 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "fixture write denied",
            ));
        }
        std::fs::write(p, bytes)
    }
    fn flush(&mut self, p: &Path) -> std::io::Result<()> {
        std::fs::File::open(p)?.sync_all()
    }
    fn rename_noreplace(&mut self, from: &Path, to: &Path) -> std::io::Result<()> {
        if self.race {
            std::fs::create_dir(to)?;
            std::fs::write(to.join("result.json"), b"existing result bytes")?;
        }
        rustix::fs::renameat_with(
            rustix::fs::CWD,
            from,
            rustix::fs::CWD,
            to,
            rustix::fs::RenameFlags::NOREPLACE,
        )
        .map_err(Into::into)
    }
    fn remove_dir_all(&mut self, p: &Path) -> std::io::Result<()> {
        assert_eq!(Some(p), self.created.first().map(PathBuf::as_path));
        self.removed.push(p.into());
        std::fs::remove_dir_all(p)
    }
}
#[test]
fn compose_request_resolution_stops_notify_without_starting_output() {
    for signal in [Signal::Int, Signal::Term] {
        let (dir, args) = setup(&format!("compose-resolver-stop-{}", signal.wire()));
        let control =
            Control::new(move |point| (point == Checkpoint::RequestBinding).then_some(signal));
        let mut io = Files::default();
        let mut signals = Finalize::default();
        let outcome = run_requests(&mut io, &mut signals, &args, &control);
        assert_eq!(outcome.status, Status::Interrupted);
        assert_eq!(
            outcome.exit_code,
            match signal {
                Signal::Int => 130,
                Signal::Term => 143,
                Signal::Timeout => 124,
            }
        );
        assert!(outcome.result.is_none());
        assert!(io.created.is_empty());
        assert!(io.removed.is_empty());
        assert_eq!(signals.0, 1);
        let receipt = archsig_common::json::parse(outcome.receipt().as_bytes()).unwrap();
        assert!(!has(&receipt, "result"));
        assert!(!arr(get(&receipt, "issues")).is_empty());
        assert!(!dir.join("out").exists());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
#[test]
fn compose_late_stops_publish_only_checked_values_with_consistent_status_and_exit() {
    let count = Rc::new(Cell::new(0usize));
    let seen = count.clone();
    let probe = Control::new(move |p| {
        if p == Checkpoint::NativeResultNode {
            seen.set(seen.get() + 1);
        }
        None
    });
    let original = evaluate_observed_bytes(
        InputSources::from_bytes(vec![D.to_vec()], L.to_vec(), A.to_vec()),
        &ASKS,
        &probe,
    )
    .unwrap();
    assert_eq!(original.status(), "complete");
    let total = count.get();
    assert!(total > 20);
    for signal in [Signal::Int, Signal::Term] {
        let (dir, args) = setup(&format!("compose-late-stop-{}", signal.wire()));
        let count = Rc::new(Cell::new(0usize));
        let seen = count.clone();
        let control = Control::new(move |p| {
            if p == Checkpoint::NativeResultNode {
                seen.set(seen.get() + 1);
            }
            (seen.get() >= total).then_some(signal)
        });
        let mut io = Files::default();
        let mut signals = Finalize::default();
        let outcome = run_requests(&mut io, &mut signals, &args, &control);
        let code = match signal {
            Signal::Int => 130,
            Signal::Term => 143,
            Signal::Timeout => 124,
        };
        assert_eq!(outcome.status, Status::Interrupted);
        assert_eq!(outcome.exit_code, code);
        assert_eq!(signals.0, 1);
        assert_eq!(count.get(), total);
        assert!(outcome.result.is_some());
        assert!(io.removed.is_empty());
        let result =
            archsig_common::json::parse(&std::fs::read(dir.join("out/result.json")).unwrap())
                .unwrap();
        assert_eq!(s(get(&result, "status")), "interrupted");
        assert_eq!(num(get(&result, "exit_code")), code as u64);
        let answer = &arr(get(&result, "answers"))[2];
        assert_eq!(s(get(answer, "status")), "established");
        assert!(has(get(answer, "outputs"), "map"));
        assert!(has(get(answer, "outputs"), "operation"));
        assert!(
            arr(get(&result, "nodes"))
                .iter()
                .all(|n| s(get(n, "state")) == "value")
        );
        assert!(!dir.read_dir().unwrap().any(|e| {
            e.unwrap()
                .file_name()
                .to_string_lossy()
                .contains(".archsig-")
        }));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
#[test]
fn compose_write_failures_remove_only_this_runs_temporary_directory() {
    for race in [false, true] {
        let (dir, args) = setup(&format!("compose-write-failure-{race}"));
        let older = dir.join(".out.archsig-older");
        std::fs::create_dir(&older).unwrap();
        std::fs::write(older.join("keep"), b"older bytes").unwrap();
        let existing = dir.join("existing");
        std::fs::create_dir(&existing).unwrap();
        std::fs::write(existing.join("result.json"), b"previous bytes").unwrap();
        let mut io = Files {
            fail_write: !race,
            race,
            ..Files::default()
        };
        let mut signals = Finalize::default();
        let outcome = run_requests(&mut io, &mut signals, &args, &Control::unlimited());
        assert_eq!(outcome.status, Status::Error);
        assert_eq!(outcome.exit_code, 74);
        assert!(outcome.result.is_none());
        assert_eq!(signals.0, 1);
        assert_eq!(io.removed.len(), 1);
        assert!(!io.removed[0].exists());
        assert_eq!(std::fs::read(older.join("keep")).unwrap(), b"older bytes");
        assert_eq!(
            std::fs::read(existing.join("result.json")).unwrap(),
            b"previous bytes"
        );
        if race {
            assert_eq!(
                std::fs::read(args.inputs.out.as_ref().unwrap().join("result.json")).unwrap(),
                b"existing result bytes"
            );
        } else {
            assert!(!args.inputs.out.as_ref().unwrap().exists());
        }
        let receipt = archsig_common::json::parse(outcome.receipt().as_bytes()).unwrap();
        assert!(!has(&receipt, "result"));
        assert_eq!(s(get(&receipt, "format")), "archsig.summary/1");
        assert!(!arr(get(&receipt, "answers")).is_empty());
        assert_eq!(outcome.issues.len(), 1);
        let issue = archsig_common::json::parse(outcome.issues[0].canonical().as_bytes()).unwrap();
        assert_eq!(s(get(&issue, "code")), "io");
        std::fs::remove_dir_all(dir).unwrap();
    }
}
