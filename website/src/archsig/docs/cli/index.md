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

ArchSig v0.6.0 exposes **16 commands** over a single Unified IR. Every flag accepts both `--flag value` and `--flag=value`. Run `archsig help <COMMAND>` or `archsig <COMMAND> --help` (`-h`, including `archsig tla export --help` and `archsig tla ingest --help`) for mode-specific options. Flags incompatible with the selected mode are never ignored—they fail explicitly with exit `64` (`conflicting_flags`).

## 1. All 16 Commands

| Category | Command | Purpose & Synopsis |
| --- | --- | --- |
| Setup & Maintenance | `init` | Initialize workspace and directories: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Format or check Unified DSL files: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Verify, relocate, or explicitly rehash `archsig.lock` (never overwrites drifted digests silently): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and `archsig.lock` under `.archsig/write.lock`: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| Setup & Maintenance | `status` | Run static checks, list declarations and missing slots, verify lock freshness: `archsig status [--freshness]` |
| Core Compute | `verify` | Verify invariants (up to 50 violations per invariant by default), evaluate views, run incremental, `--all-words`, or `--closed-scope` checks: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval VIEW \| --on H \| --all-words \| --closed-scope]` |
| Core Compute | `solve` | Search repairs, minimize edit scope/cost, diagnose unsatisfiability, compare future requirements, explain rejected edits: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| Core Compute | `compose` | Assemble team models, merge PR handles, check API visibility, verify internal swaps, plan staged rollouts, compare coarse/fine granularity: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| Core Compute | `triage` | Prioritize conflicting source readings (MUS) and verify cross-service alias equivalence: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| Core Compute | `plan-obs` | Plan minimal next reads, multi-interpretation decision trees, trace model reconstruction, and boundary sufficiency checks: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| Core Compute | `diff` | Compute dependency impact from changed files and compare snapshots or candidate handles: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| Inspection & Bridge | `show` | Inspect saved handle details, candidate assignments, and `evidence.json`: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspection & Bridge | `explain` | Explain verdict grounds offline (observed facts, applicability, backends/certificates, `ir_sync`): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Inspection & Bridge | `tla` (`export` / `ingest`) | Bidirectional TLA+/TLC bridge from Unified IR: `archsig tla export ...` / `archsig tla ingest ...` |
| Info | `version` | Emit binary version, `format: "archsig.response/1"`, and `semantics: "archsig/0.6.0"`: `archsig version` |
| Info | `help` | List commands and global flags: `archsig help [COMMAND]` |

## 2. Common Global Flags

| Flag | Description | Default |
| --- | --- | --- |
| `--workspace PATH` | Explicit `archsig.workspace` path | `./archsig.workspace` |
| `--root PATH` | Override source repository root | `workspace.root` |
| `--schema PATH` | Explicit `.atoms` path (repeatable / CSV) | `workspace.schemas` |
| `--law PATH` | Explicit `.law` path (repeatable / CSV) | `workspace.laws` |
| `--map PATH` | Explicit `.archmap` path (repeatable / CSV) | `workspace.maps` |
| `--locked` | Forbid updating `archsig.lock`; fail with exit `65` on any drift | Off |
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
| `--no-fsync` | Skip `fsync` on write (for ephemeral tests) | Off |
| `--verbose` / `--progress` | Emit progress and selected backends to `stderr` | Off |

## 3. Automatic Backend Selection & Handle Chaining

You never select internal solver names manually. The problem compiler maps your command, flags, and Unified IR structure to exact algebraic, finite-domain, integer Smith Normal Form (SNF), or bounded model-checking backends, returning deterministic typed handles (`h_<cmd3>_<hex>` / `h_...#0`):

- **Incremental observation loop**: `verify` (`undetermined`) -> `plan-obs --from <handle>` -> `record` -> `verify`
- **Repair inspection & re-verification**: `solve` -> `show <handle>#0 --evidence` -> `explain <handle> -H` -> `verify --on <handle>#0`
- **Concurrent PR merge**: Parallel `solve` handles -> `compose --merge <h1#0> <h2#0>`
- **Diff & TLA+ handoff**: `solve` -> `diff v0 --on <handle>#0` or `tla export --on <handle>#0`

Additional execution semantics:
- **Snapshot binding & open-domain coverage**: Pass `--bind param=@snapshot/subject` to bind a specific subject; unbound entity parameters expand across all matching subjects in the snapshot. Type-wide `forall x: E` checks require matching `complete E` (or `complete E where field == subj`) records via `archsig record --complete ...`; missing coverage returns `undetermined` (`unobserved_dependency`) while preserving concrete counterexamples (`refuted`).
- **Missing-slot quantifier analysis & migration protocols**: `solve` and `plan-obs` evaluate whether a valid or unique common repair exists across finite missing-slot completions and compute minimal separating observation sets. `compose --migrate` enumerates equal-cost optimal paths and rejects unsafe direct switches in phase-guarded protocols.
- **Deterministic parallelism**: `--jobs N` produces byte-identical `stdout` JSON and `evidence.json` SHA-256 digests compared to `--jobs 1`.

## 4. Practical Command Patterns

```sh
# 1. Batch observation capture in one atomic transaction (from stdin JSONL)
archsig record --map maps/billing.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_core","via":"static_analysis","mode":"observed","at":"src/billing.rs:1-4","subject":"inv1:Invoice","set":{"subtotal":"1000","discount":"300","total":"800"}}
EOF

# 2. Record open-domain completeness for `forall x: Invoice` invariants
archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-4 \
  --complete Billing.Invoice

# 3. Control violation enumeration cap (default: 50 per invariant)
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# 4. Inspect why a specific edit is rejected (non-short-circuiting)
#    Unspecified fields stay pinned to their snapshot baseline; `=missing` tests a missing slot
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --why-not inv1.discount=100 -H

# 5. Offline explanation of a saved handle (4 sections with -H; reports ir_sync state)
archsig explain h_sol_XXXXXX -H

# 6. TLA+ export (deadlock check enabled by default) and TLC log ingest
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```

For the full response envelope schema and all 10 exit codes, see [Unified DSL & I/O](../dsl/).
