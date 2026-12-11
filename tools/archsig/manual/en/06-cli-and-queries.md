# Chapter 6: CLI Command Reference (All 16 Commands)

[<- Chapter 5: Practical Use Cases](05-use-cases.md) | [Back to Contents](README.md) | [Next: Troubleshooting ->](07-troubleshooting.md)

## 1. All 16 Commands

All flags support both `--flag value` and `--flag=value`. Run `archsig help <COMMAND>` for command-specific synopsis.

| Category | Command | Purpose & Synopsis |
| --- | --- | --- |
| Setup & Maintenance | `init` | Initialize workspace: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Format/check Unified DSL files: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Manage `archsig.lock` (never overwrites drifted digests silently): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and `archsig.lock` under `.archsig/write.lock`: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| Setup & Maintenance | `status` | Run static checks, list declarations/missing slots, check lock freshness: `archsig status [--freshness]` |
| Core Compute | `verify` | Verify invariants (enumerates up to 50 violations per invariant by default, reporting total/truncated), evaluate views, run partial/all-word/closed-scope checks: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval VIEW \| --on H \| --all-words \| --closed-scope]` |
| Core Compute | `solve` | Search repairs, minimal edit scopes, Pareto frontiers, diagnostics, future-req, why-not: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| Core Compute | `compose` | Assemble, merge PR handles, complete visibility, swap internals, migrate, compare reading resolutions: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| Core Compute | `triage` | Triage conflicting source candidates and contextual aliases: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| Core Compute | `plan-obs` | Track missing dependencies, multi-interpretation plans, linear realization, fiber sufficiency: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| Core Compute | `diff` | Compute dependency impact and compare snapshots/candidate handles: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| Inspection & Bridge | `show` | Inspect saved handle details, candidate assignments, and `evidence.json`: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspection & Bridge | `explain` | Explain verdict grounds offline (observed facts, scope, backends/certificates, `ir_sync`): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Inspection & Bridge | `tla` (`export` / `ingest`) | Bidirectional TLA+/TLC bridge from Unified IR: `archsig tla export ...` / `archsig tla ingest ...` |
| Info | `version` | Emit binary version and `semantics: "archsig/0.6.0"`: `archsig version` |
| Info | `help` | List commands and global flags: `archsig help [COMMAND]` |

---

## 2. Common Global Flags

| Flag | Description | Default |
| --- | --- | --- |
| `--workspace PATH` | Explicit `archsig.workspace` path | `./archsig.workspace` |
| `--root PATH` | Override source repository root | `workspace.root` |
| `--schema PATH` | Explicit `.atoms` path (repeatable/CSV) | `workspace.schemas` |
| `--law PATH` | Explicit `.law` path (repeatable/CSV) | `workspace.laws` |
| `--map PATH` | Explicit `.archmap` path (repeatable/CSV) | `workspace.maps` |
| `--locked` | Forbid updating `archsig.lock`; fail with exit `65` on any drift | Off |
| `--no-root` | Skip real source freshness checks (`source_freshness: "unchecked"`) | Off |
| `--no-cache` | Bypass `.archsig/cache/` command cache | Off |
| `-H`, `--human` | Human-readable output (shorthand for `--format human`) | `json` |
| `--format json\|pretty\|human` | Output format (`json` emits deterministic 1-line JSON) | `json` |
| `--full-evidence` | Expand full evidence inline on `stdout` | Off |
| `--limit KEY=N` | Override any of the 50 SHIGURE resource limits (repeatable) | `workspace` / defaults |
| `--timeout DURATION` | Cooperative timeout (`500ms`, `30s`, `2m`, `1h`) -> exit `124` | Unlimited |
| `--jobs N` | Deterministic parallel worker count (byte-identical to `--jobs 1`) | `1` |
| `--max-file-bytes N` | Maximum readable file size in bytes | `67108864` (64 MiB) |
| `--out DIR` | Write `response.json` + `evidence.json` (or TLA+ outputs) to `DIR` | `.archsig/` only |
| `--overwrite` | Allow replacing existing `--out DIR` (symlinks always rejected) | Off |
| `--create-parents` | Create missing parent directories for `--out DIR` | Off |
| `--no-fsync` | Skip `fsync` on write (for ephemeral tests) | Off |
| `--verbose` / `--progress` | Emit progress and selected backends to `stderr` | Off |

---

## 3. Automatic Backend Selection & Handle Chaining

You never select internal solver names manually. The problem compiler maps your command + flags + Unified IR structure to exact algebraic, finite, integer SNF, or bounded model-checking backends, returning typed handles (`h_...` / `h_...#0`):

- `verify` (`undetermined`) -> `plan-obs --from <handle>`
- `solve` -> `show <handle>#0 --evidence` -> `verify --on <handle>#0`
- Parallel `solve` handles -> `compose --merge <h1#0> <h2#0>`
- `solve` -> `diff v0 --on <handle>#0` or `tla export --on <handle>#0`
- **Snapshot binding & open-domain coverage**: Pass `--bind param=@snapshot/subject` to bind a parameter; type-wide `forall x: E` checks require matching `complete E` (or `complete E where field == subj`) records via `archsig record --complete ...`, returning `undetermined` (`unobserved_dependency`) when uncovered while preserving concrete refutations (`refuted`).
- **Missing-slot quantifier analysis & migration path checks**: `solve` / `plan-obs` evaluate whether a valid or common unique repair exists across finite missing-slot completions and compute minimal separating observation sets; `compose --migrate` enumerates alternative equal-cost optimal paths and checks phase-guarded protocols against unsafe direct switching.
