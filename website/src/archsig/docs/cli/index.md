---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "CLI & Query Reference — ArchSig v0.6.1"
heading: "CLI Command Reference (All 16 Commands)"
eyebrow: "DOCS // CLI REFERENCE"
description: "Complete CLI reference for ArchSig v0.6.1: all 16 commands, 20 global flags, handle chaining (h_...#0), automatic backend routing, and practical command patterns."
order: 215
llmsLabel: "ArchSig Docs: CLI Reference (EN)"
---

> **What you will learn**: This page is your complete reference for all 16 ArchSig v0.6.1 CLI commands, all 20 global flags, and how commands chain together using result handles (`h_...#0`). It also includes copy-paste command patterns for everyday and advanced workflows.

Every flag accepts both `--flag value` and `--flag=value`. Run `archsig help <COMMAND>` or `archsig <COMMAND> --help` (`-h`, including `archsig tla export --help` and `archsig tla ingest --help`) for mode-specific options. Flags that do not apply to the chosen mode are never silently ignored—they exit `64` (`conflicting_flags`).

## 1. All 16 Commands

| Category | Command | Purpose & Synopsis |
| --- | --- | --- |
| Setup & Maintenance | `init` | Create a new workspace and directory layout: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Format or check Unified DSL files: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Check, relocate, or explicitly rehash `archsig.lock` (never overwrites drifted digests silently): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and sync explicit `--at` anchors in `archsig.lock` under `.archsig/write.lock` (blocks conflicting `llm_candidate` overwrites of `static_analysis`/`human_adopted` facts; supports `--batch`, `--on`, and `--adopt`): `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|-> \| --on HANDLE[#IDX] --snapshot ID \| --adopt TRIAGE_HANDLE[#IDX] --snapshot ID)` |
| Setup & Maintenance | `status` | Run static checks, list declarations and missing slots, verify lock freshness: `archsig status [--freshness]` |
| Core Compute | `verify` | Check invariants (up to 50 violations per invariant by default; optional non-blocking advisories via `--include-optional`), evaluate views, or run incremental (`--from-diff`), `--all-words`, or `--closed-scope` checks: `archsig verify [--snapshot S] [--law-module M] [--target DECL]... [--max-violations N \| --all-violations] [--include-optional] [--eval VIEW \| --on H \| --from-diff H [--baseline H] \| --all-words [--op OP]... \| --closed-scope]` |
| Core Compute | `solve` | Search repairs (including `--each-violating` batch repair and minimal-delta ranking), reuse prior handles (`--from`), minimize edit scope/cost, diagnose unsatisfiability, compare future requirements, or explain rejected edits: `archsig solve (--change DECL \| --from HANDLE [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL] [--req-dir P=V]...) [--snapshot S \| --on H] [--law-module M] [--each-violating] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| Core Compute | `compose` | Join team models, merge PR handles (with optional `--law-module MOD` filtering), check API visibility, verify internal swaps, plan staged rollouts, or compare coarse/fine granularity: `archsig compose (--assemble \| --merge ... [--law-module MOD] \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| Core Compute | `triage` | Rank conflicting source readings (including finite enums and finite `Text` candidates), compare multiple observer snapshots (`--compare`), and verify cross-service alias equivalence: `archsig triage ([--snapshot S] \| --compare S1 S2... \| --aliases ...) [--law-module M] [--target DECL]...` |
| Core Compute | `plan-obs` | Plan minimal next observations, multi-interpretation adaptive trees, trace reconstruction/prediction, operation-graph checks, boundary sufficiency, and Law-driven QA tests & coverage: `archsig plan-obs (--from H \| --interpretation ID [--goal G] [--observe K=V]... [--adaptive] \| --from-trace ID [--predict W]... \| --op-graph [--snapshot S] [--expose E]... [--law-module M] \| --check-fibers \| --test-cases [--from-diff H \| --from-tla H \| --on H] \| --coverage)` |
| Core Compute | `diff` | Extract impacted rules from file paths (`--changed`) or unified diff hunks (`--changed-diff -`, separating `unmodeled_changed_path`) and compare snapshots or candidate handles: `archsig diff (--impact [--changed PATH\|-] [--changed-diff PATH\|-] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| Inspection & Bridge | `show` | View saved handle details, candidate assignments, and `evidence.json`: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspection & Bridge | `explain` | Print offline verdict grounds (observed facts, applicability, backends/certificates, `ir_sync` + `drifted` rerun guidance): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Inspection & Bridge | `tla` (`export` / `ingest`) | Bidirectional TLA+/TLC bridge (`--from-mapping`, multi-subject, `--op`, `--state-constraint`, `--eventually`/`--fairness`, 6 ingestion outcomes + timeline): `archsig tla export ...` / `archsig tla ingest ...` |
| Info | `version` | Print binary version (`0.6.1`), `format: "archsig.response/1"`, and `semantics: "archsig/0.6.0"`: `archsig version` |
| Info | `help` | List commands and global flags: `archsig help [COMMAND]` |

## 2. All 20 Global Flags

| Flag | What It Does | Default |
| --- | --- | --- |
| `--workspace PATH` | Explicit `archsig.workspace` path | `./archsig.workspace` |
| `--root PATH` | Override source repository root | `workspace.root` |
| `--schema PATH` | Explicit `.atoms` path (repeatable / CSV) | `workspace.schemas` |
| `--law PATH` | Explicit `.law` path (repeatable / CSV) | `workspace.laws` |
| `--map PATH` | Explicit `.archmap` path (repeatable / CSV) | `workspace.maps` |
| `--locked` | Forbid updating `archsig.lock`; exit `65` on any drift | Off |
| `--no-root` | Skip real source freshness checks (`source_freshness: "unchecked"`) | Off |
| `--no-cache` | Bypass `.archsig/cache/` command cache | Off |
| `-H`, `--human` | Human-readable output (shorthand for `--format human`) | `json` |
| `--format json\|pretty\|human` | Output format (`json` emits deterministic 1-line JSON) | `json` |
| `--full-evidence` | Expand full `evidence.json` inline on `stdout` | Off |
| `--limit KEY=N` | Override any of the 50 SHIGURE resource limits (repeatable) | `workspace` / defaults |
| `--timeout DURATION` | Cooperative timeout (`500ms`, `30s`, `2m`, `1h`) -> exit `124` | Unlimited |
| `--jobs N` | Deterministic parallel worker count (byte-identical to `--jobs 1`) | `1` |
| `--max-file-bytes N` | Maximum readable file size in bytes | `67108864` (64 MiB) |
| `--out DIR` | Write `response.json` + `evidence.json` (or TLA+ outputs) to `DIR` | `.archsig/` only |
| `--overwrite` | Allow replacing existing `--out DIR` (symlinks always rejected) | Off |
| `--create-parents` | Create missing parent directories for `--out DIR` | Off |
| `--no-fsync` | Skip `fsync` on write (useful in ephemeral tests) | Off |
| `--verbose` / `--progress` | Print progress and selected backends to `stderr` | Off |

## 3. Automatic Solver Routing & Handle Chaining

You never pick internal solver engines by hand. ArchSig inspects your command, flags, and Unified IR and routes automatically across 38 exact algebraic, finite-domain, integer Smith Normal Form (SNF), or bounded model-checking backends. Each compute run returns a deterministic handle (`h_<cmd3>_<hex>` / `h_...#0`) you can pass directly to the next command:

- **Incremental observation loop**: `verify` (`undetermined`) -> `plan-obs --from <handle>` -> `record` -> `verify`
- **Inspect, reuse & verify a repair**: `solve --optimize scope,cost` -> `solve --from <handle>#0` -> `explain <handle> -H` -> `verify --on <handle>#0`
- **Diff-scoped incremental CI & QA**: `git diff -U0 | diff --impact --changed-diff -` -> `verify --from-diff <h_dif>` / `plan-obs --test-cases --from-diff <h_dif>`
- **Multi-observer convergence**: `triage --compare s1 s2 s3` -> `record --adopt <h_tri>#0`
- **Merge concurrent PRs**: Parallel `solve` handles -> `compose --merge <h1#0> <h2#0> [<h3#0>] [--law-module M]`
- **TLA+ round-trip to regression tests**: `tla export` -> TLC -> `tla ingest` -> `plan-obs --test-cases --from-tla <h_tla>`

Good-to-know execution rules:
- **Subject binding & open-domain coverage**: Pass `--bind param=@snapshot/subject` to target one subject; unbound entity parameters expand across every matching subject in the snapshot. Type-wide `forall x: E` checks need matching `complete E` (or `complete E where field == subj`) records via `archsig record --complete ...`. Without them, ArchSig returns `undetermined` (`unobserved_dependency`) while still surfacing any concrete counterexamples (`refuted`).
- **Missing-slot repair & migration checks**: `solve` and `plan-obs` test whether a valid or unique common repair exists across finite missing-slot completions and compute minimal separating reads. `compose --migrate` enumerates equal-cost optimal paths and rejects unsafe direct switches in phase-guarded protocols.
- **Byte-identical parallelism**: `--jobs N` produces the exact same `stdout` JSON and `evidence.json` SHA-256 hash as `--jobs 1`.

## 4. Copy-Paste Command Patterns

```sh
# 1. Record multiple observations in one atomic transaction (from stdin JSONL)
archsig record --map maps/topology.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_timeouts","via":"static_analysis","mode":"observed","at":"src/gateway_timeouts.ts:1-6","subject":"t1:TimeoutChain","set":{"gateway_ms":"1000","auth_ms":"180","db_ms":"40","overhead_ms":"750"}}
EOF

# 2. Audit blocking required invariants alongside non-blocking optional advisories
archsig verify --snapshot v_dev_defaults --include-optional --locked -H

# 3. Inspect why a proposed fix fails (non-short-circuiting) or batch-repair multiple subjects
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H
archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H

# 4. Extract hunk-precise impacted laws from unified diff, run incremental verify & QA compression
git diff -U0 | archsig diff --impact --changed-diff -
archsig verify --from-diff h_dif_XXXXXX --baseline h_ver_YYYYYY -H
archsig plan-obs --test-cases --from-diff h_dif_XXXXXX --snapshot v2_hardened -H

# 5. Compare multiple observer snapshots and promote the human-confirmed choice via --adopt
archsig triage --compare obs_auditor obs_architect obs_qa -H
archsig record --map maps/cfg.archmap --adopt h_tri_XXXXXX#0 \
  --snapshot v2_adopted --extends v1 --origin human_adjudicated

# 6. Export to TLA+ (deadlock check on by default), ingest TLC results, and derive regression tests
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0 -H
```

For the full response JSON schema and all 10 exit codes, see [Unified DSL & I/O](../dsl/).
