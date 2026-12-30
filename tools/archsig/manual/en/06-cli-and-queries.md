# Chapter 6: CLI Command Reference (All 16 Commands)

[<- Chapter 5: Practical Use Cases](05-use-cases.md) | [Back to Contents](README.md) | [Next: Troubleshooting ->](07-troubleshooting.md)

## 1. All 16 Commands

All flags support both `--flag value` and `--flag=value`. Run `archsig help <COMMAND>` or `archsig <COMMAND> --help` (`-h`, including `archsig tla export --help` and `archsig tla ingest --help`) for command- and mode-specific options. Flags incompatible with the selected mode are never ignored—they fail explicitly with exit `64` (`conflicting_flags`).

| Category | Command | Purpose & Synopsis |
| --- | --- | --- |
| Setup & Maintenance | `init` | Initialize workspace: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Format/check Unified DSL files: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Manage `archsig.lock` (never overwrites drifted digests silently): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and sync explicitly re-observed `--at` anchors in `archsig.lock` under `.archsig/write.lock` (blocks conflicting `llm_candidate` overwrites of `static_analysis`/`human_adopted` facts and guides `--candidate`; supports `--batch`, `--on`, and `--adopt`): `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|-> \| --on HANDLE[#IDX] --snapshot ID \| --adopt TRIAGE_HANDLE[#IDX] --snapshot ID)` |
| Setup & Maintenance | `status` | Run static checks, list declarations/missing slots, check lock freshness: `archsig status [--freshness]` |
| Core Compute | `verify` | Verify invariants (up to 50 violations per invariant by default; optional non-blocking advisories via `--include-optional`), evaluate views, run partial/incremental/all-words/closed-scope checks: `archsig verify [--snapshot S] [--law-module M] [--target DECL]... [--max-violations N \| --all-violations] [--include-optional] [--eval VIEW \| --on H \| --from-diff H [--baseline H] \| --all-words [--op OP]... \| --closed-scope]` |
| Core Compute | `solve` | Search repairs (including multi-subject independent repair via `--each-violating` and minimal-delta candidate ranking), reuse prior certificates (`--from` with optional `--allow-scope`/`--freeze`/`--change`/`--req-dir`), minimize edit scope/cost, diagnose failures, compare future requirements, explain rejected edits: `archsig solve (--change DECL \| --from HANDLE [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL] [--req-dir P=V]...) [--snapshot S \| --on H] [--law-module M] [--each-violating] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| Core Compute | `compose` | Assemble team models, merge PR handles (with optional `--law-module MOD` filtering), check API visibility, verify internal swaps, plan staged rollouts, compare spec vs. impl granularity: `archsig compose (--assemble \| --merge ... [--law-module MOD] \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| Core Compute | `triage` | Prioritize conflicting source readings (including finite enums and finite `Text` candidates), compare multiple observer snapshots (`--compare`), and check cross-service alias equivalence: `archsig triage ([--snapshot S] \| --compare S1 S2... \| --aliases ...) [--law-module M] [--target DECL]...` |
| Core Compute | `plan-obs` | Find missing observations, compare goals/adaptive narrowing, reconstruct/predict trace models, check operation-graph determination, derive Law-driven QA tests & coverage: `archsig plan-obs (--from H \| --interpretation ID [--goal G] [--observe K=V]... [--adaptive] \| --from-trace ID [--predict W]... \| --op-graph [--snapshot S] [--expose E]... [--law-module M] \| --check-fibers \| --test-cases [--from-diff H \| --from-tla H \| --on H] \| --coverage)` |
| Core Compute | `diff` | Compute dependency impact (supports `--changed -` paths, `--changed-diff -` unified diff hunks, and unmodeled path classification) and compare snapshots/candidate handles: `archsig diff (--impact [--changed PATH\|-] [--changed-diff PATH\|-] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| Inspection & Bridge | `show` | Inspect saved handle details, candidate assignments, and `evidence.json`: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspection & Bridge | `explain` | Explain verdict grounds offline in English (observed facts, scope, backends/certificates, `ir_sync` + `drifted` rerun guidance): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Inspection & Bridge | `tla` (`export` / `ingest`) | Bidirectional TLA+/TLC bridge (`--from-mapping`, multi-subject, `--op`, `--state-constraint`, `--eventually`/`--fairness`, 6 ingestion outcomes + timeline): `archsig tla export ...` / `archsig tla ingest ...` |
| Info | `version` | Emit binary version (e.g. `0.6.1`) and `semantics: "archsig/0.6.0"`: `archsig version` |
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
- **`--jobs N` determinism**: `--jobs 1` and `--jobs 4` produce byte-identical JSON ordering and SHA-256 digests.

---

## 4. Practical Command Patterns

```sh
# Batch observation capture in one atomic transaction (from stdin JSONL)
archsig record --map maps/topology.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_timeouts","via":"static_analysis","mode":"observed","at":"src/gateway_timeouts.ts:1-6","subject":"t1:TimeoutChain","set":{"gateway_ms":"1000","auth_ms":"180","db_ms":"40","overhead_ms":"750"}}
EOF

# Record open-domain completeness for `forall x: TimeoutChain` invariants
archsig record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-6 \
  --complete ServiceTopology.TimeoutChain

# Control violation enumeration cap (default: 50 per invariant)
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# Audit blocking required invariants alongside non-blocking optional advisories (--locked requires existing archsig.lock)
archsig verify --snapshot v_dev_defaults --include-optional --locked -H

# Inspect why a specific complete-patch assignment is rejected (non-short-circuiting)
# Unspecified fields stay pinned to their snapshot baseline; `=missing` tests a missing slot
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# Repair multiple independent violating subjects in a single composed handle
archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H

# Extract hunk-precise impacted laws from unified diff and run incremental re-verification
git diff -U0 | archsig diff --impact --changed-diff -
archsig verify --from-diff h_dif_XXXXXX --baseline h_ver_YYYYYY -H

# Compare multiple observer snapshots and promote the human-confirmed choice via --adopt
archsig triage --compare obs_auditor obs_architect obs_qa -H
archsig record --map maps/cfg.archmap --adopt h_tri_XXXXXX#0 \
  --snapshot v2_adopted --extends v1 --origin human_adjudicated

# Offline explanation of a saved handle (4 sections with -H; reports ir_sync state)
archsig explain h_sol_XXXXXX -H

# TLA+ export (deadlock check enabled by default; disable via --no-check-deadlock) & ingest
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```
