---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "CLI & Query Reference — ArchSig v0.6.0"
heading: "CLI Command Reference (All 16 Commands)"
eyebrow: "DOCS // CLI REFERENCE"
description: "Complete CLI reference for ArchSig v0.6.0: all 16 commands, 20 global flags, handle chaining (h_...#0), automatic backend routing, and practical command patterns."
order: 215
llmsLabel: "ArchSig Docs: CLI Reference (EN)"
---

> **What you will learn**: This page is your complete reference for all 16 ArchSig CLI commands, all 20 global flags, and how commands chain together using result handles (`h_...#0`). It also includes copy-paste command patterns for everyday workflows.

Every flag accepts both `--flag value` and `--flag=value`. Run `archsig help <COMMAND>` or `archsig <COMMAND> --help` (`-h`, including `archsig tla export --help` and `archsig tla ingest --help`) for mode-specific options. Flags that do not apply to the chosen mode are never silently ignored—they exit `64` (`conflicting_flags`).

## 1. All 16 Commands

| Category | Command | Purpose & Synopsis |
| --- | --- | --- |
| Setup & Maintenance | `init` | Create a new workspace and directory layout: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Format or check Unified DSL files: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Check, relocate, or explicitly rehash `archsig.lock` (never overwrites drifted digests silently): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and `archsig.lock` under `.archsig/write.lock`: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| Setup & Maintenance | `status` | Run static checks, list declarations and missing slots, verify lock freshness: `archsig status [--freshness]` |
| Core Compute | `verify` | Check invariants (up to 50 violations per invariant by default), evaluate views, or run incremental, `--all-words`, or `--closed-scope` checks: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval VIEW \| --on H \| --all-words \| --closed-scope]` |
| Core Compute | `solve` | Search repairs, minimize edit scope/cost, diagnose unsatisfiability, compare future requirements, or explain rejected edits: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| Core Compute | `compose` | Join team models, merge PR handles, check API visibility, verify internal swaps, plan staged rollouts, or compare coarse/fine granularity: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| Core Compute | `triage` | Rank conflicting source readings (MUS) and verify cross-service alias equivalence: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| Core Compute | `plan-obs` | Plan minimal next observations, multi-interpretation decision trees, trace model reconstruction, and boundary sufficiency checks: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| Core Compute | `diff` | List rules impacted by changed files (via recorded anchors) and compare snapshots or candidate handles: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| Inspection & Bridge | `show` | View saved handle details, candidate assignments, and `evidence.json`: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspection & Bridge | `explain` | Print offline verdict grounds (observed facts, applicability, backends/certificates, `ir_sync`): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Inspection & Bridge | `tla` (`export` / `ingest`) | Two-way TLA+/TLC bridge from Unified IR: `archsig tla export ...` / `archsig tla ingest ...` |
| Info | `version` | Print binary version, `format: "archsig.response/1"`, and `semantics: "archsig/0.6.0"`: `archsig version` |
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

You never pick internal solver engines by hand. ArchSig inspects your command, flags, and Unified IR and routes automatically to exact algebraic, finite-domain, integer Smith Normal Form (SNF), or bounded model-checking backends. Each compute run returns a deterministic handle (`h_<cmd3>_<hex>` / `h_...#0`) you can pass directly to the next command:

- **Incremental observation loop**: `verify` (`undetermined`) -> `plan-obs --from <handle>` -> `record` -> `verify`
- **Inspect & verify a repair**: `solve` -> `show <handle>#0 --evidence` -> `explain <handle> -H` -> `verify --on <handle>#0`
- **Merge concurrent PRs**: Parallel `solve` handles -> `compose --merge <h1#0> <h2#0>`
- **Diff & TLA+ export**: `solve` -> `diff v0 --on <handle>#0` or `tla export --on <handle>#0`

Good-to-know execution rules:
- **Subject binding & open-domain coverage**: Pass `--bind param=@snapshot/subject` to target one subject; unbound entity parameters expand across every matching subject in the snapshot. Type-wide `forall x: E` checks need matching `complete E` (or `complete E where field == subj`) records via `archsig record --complete ...`. Without them, ArchSig returns `undetermined` (`unobserved_dependency`) while still surfacing any concrete counterexamples (`refuted`).
- **Missing-slot repair & migration checks**: `solve` and `plan-obs` test whether a valid or unique common repair exists across finite missing-slot completions and compute minimal separating reads. `compose --migrate` enumerates equal-cost optimal paths and rejects unsafe direct switches in phase-guarded protocols.
- **Byte-identical parallelism**: `--jobs N` produces the exact same `stdout` JSON and `evidence.json` SHA-256 hash as `--jobs 1`.

## 4. Copy-Paste Command Patterns

```sh
# 1. Record multiple observations in one atomic transaction (from stdin JSONL)
archsig record --map maps/billing.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_core","via":"static_analysis","mode":"observed","at":"src/billing.rs:1-4","subject":"inv1:Invoice","set":{"subtotal":"1000","discount":"300","total":"800"}}
EOF

# 2. Mark an entity type complete for `forall x: Invoice` invariants
archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-4 \
  --complete Billing.Invoice

# 3. Adjust how many violations are listed per invariant (default: 50)
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# 4. See every reason a specific edit is rejected (no short-circuiting)
#    Unspecified fields stay pinned to their snapshot baseline; `=missing` tests a missing slot
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --why-not inv1.discount=100 -H

# 5. Inspect a saved handle offline (4 sections with -H; reports ir_sync state)
archsig explain h_sol_XXXXXX -H

# 6. Export to TLA+ (deadlock check on by default) and import TLC results
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```

For the full response JSON schema and all 10 exit codes, see [Unified DSL & I/O](../dsl/).
