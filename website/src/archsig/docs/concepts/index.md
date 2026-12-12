---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Concepts & Discipline — ArchSig v0.6.0"
heading: "Concepts & Verification Discipline"
eyebrow: "DOCS // CONCEPTS"
description: "Core concepts of ArchSig v0.6.0: six core terms, three-layer separation, three-valued verdicts (established / refuted / undetermined), provenance separation, and archsig.lock SSOT."
order: 211
llmsLabel: "ArchSig Docs: Concepts & Discipline (EN)"
---

> **What you will learn**: This page explains ArchSig's core mental model—how it separates vocabulary, rules, and observed facts, and what its three verdicts (`established`, `refuted`, `undetermined`) mean. You will also learn how ArchSig tracks where each fact came from and keeps line numbers in sync via `archsig.lock`.

ArchSig does not directly parse or statically analyze your source code. Instead, external observation (static analyzers, runtime traces, AI coding agents, or engineers) records source-anchored facts into `.archmap`, and ArchSig keeps vocabulary, design rules, and those observations in separate files. Because those layers never mix, every check, repair suggestion, and merge verdict stays reproducible, traceable to exact source lines, and free of silent guesswork.

## 1. What ArchSig Computes

With one standalone binary and plain-text DSL files, ArchSig handles six everyday verification jobs:

- **Check observed facts against specs (`verify`)**: Test whether facts recorded in `.archmap` from your codebase satisfy your Laws, and report violations with 1-based file paths, line ranges, and auditable evidence.
- **Verify incrementally and plan next observations (`verify` / `plan-obs`)**: When parts of the codebase have not been observed yet, ArchSig refuses to guess. It decides what it can from recorded facts and lists the smallest set of fields to observe next.
- **Compute repairs and compare designs (`solve`)**: Declare what must stay untouched (`fix`) and what may change (`allow`). ArchSig finds valid repairs, minimizes edit scope and cost, explains every reason a proposed edit fails (`--why-not`), and tests resilience to future requirements (`--future-req`).
- **Sort out conflicting sources and aliases (`triage`)**: When static analysis, LLM code readings, and specs disagree, ArchSig isolates minimal conflict sets (MUS) so you inspect the highest-value lines first—and checks whether two service IDs can safely be merged as aliases.
- **Combine team models, PRs, and staged rollouts (`compose`)**: Join models owned by different teams, check if concurrent PRs merge safely, verify internal refactors behind a fixed public API, and plan step-bounded migrations.
- **Detect anchor drift and narrow impact (`lock` / `status` / `diff`)**: Check anchored excerpts against files on disk, relocate pure line shifts automatically, list only the rules affected by edited files, and compare verdicts before and after a change.

## 2. Three-Layer Separation & Data Flow

ArchSig v0.6.0 uses one Unified DSL with a single grammar and type system split into three clean layers:

1. **Schema (`*.atoms`)**: Your shared, language-independent vocabulary—entities, fields, enums and algebraic `data` types, ownership (`Owned`), references (`Ref`), directed edges (`arrow`), and cross-model alignments (`align`).
2. **Law (`*.law`)**: Your rules and allowed changes, written with 7 orthogonal primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`).
3. **Observation (`*.archmap`)**: Source-anchored facts recorded from real code by static analyzers, runtime traces, AI coding agents, or engineers (`subject`, `update`, `remove`, `complete`), unconfirmed hypotheses (`candidate`), competing interpretations (`interpretation`), and black-box I/O logs (`trace`). Observation files can never reference `.law` rules or smuggle in pre-baked verdict flags.

```text
User (Policy & Human Gate Approval)
  │
  ▼
External Observation (Static Analyzers / Runtime Traces / AI Agents + SKILLs)
  ▲  (reads target source code & logs)
  ▼
Unified DSL (.atoms / .law / .archmap / archsig.workspace / archsig.lock)
  │
  ▼
ArchSig CLI: Unified IR & Type Check ──► SHIGURE Engine
  │                                          ▲
  ▼                                          │ (tla export / ingest)
archsig.response/1 + evidence.json           ▼
  + 1-based locations[] + next_actions[]   TLA+ / TLC (Optional Bridge)
```

## 3. Six Core Terms

ArchSig keeps its terminology small—six terms with straightforward engineering meanings:

| Term | Plain Meaning | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | Single-binary CLI powered by the SHIGURE engine, running all 16 commands over Unified IR |
| **SHIGURE engine** | Exact constraint solver | The Rust implementation of SHIGURE that solves linear, polynomial, integer, and graph constraints |
| **Schema (`*.atoms`)** | Shared vocabulary & types | Code-independent entities, fields, algebraic `data` types, ownership, and cross-model alignments |
| **Atom** | One observed fact | A single fact tied to a 1-based line range (`@ "rel/path:L1-L2"`), fact status, and acquisition method |
| **ArchMap (`*.archmap`)** | Observation snapshot file | Collected facts, disputed `candidate`s, `interpretation` branches, and black-box `trace` tables |
| **Law (`*.law`)** | Architecture & design rules | Rules, boundaries, transitions, repairs, and migrations declared via the 7 primitives in `*.law` |

## 4. Three-Valued Verdicts (No Silent Passes)

Every compute command returns one of three explicit verdicts:

| CLI Verdict | Exit Code | Plain Meaning | What It Tells You |
| --- | ---: | --- | --- |
| `established` | `0` | Established (Pass) | The rules hold on the observed model—or valid repair, merge, or migration candidates were computed and independently re-checked on the model. |
| `refuted` | `1` | Refuted (Violation / Obstruction) | A rule violation (with 1-based `locations[]`), conflicting candidate set, provably unsolvable repair (with machine-checked `empty_witness`), or stale source anchor was found. |
| `undetermined` | `2` | Undetermined (Need more info / Boundary) | Required facts are `missing`, zero interpretation branches match, a numeric-guarded operation needs model checking under `--all-words`, a nonlinear `Q`/`Z` boundary was hit, or a solver limit was reached. |

An `undetermined` verdict is not a crash or a fallback. ArchSig never fills in missing facts with `0`, `false`, `[]`, or `none`. Instead, it returns one of 26 exact `UndeterminedCode`s along with `missing_slots[]` and actionable `next_actions[]`.

### Five Non-Confusion Rules

1. **Missing (`missing`) is not `0`, `false`, `[]`, or `none`**: Unobserved slots stay `missing`—ArchSig never fabricates default values.
2. **A rational/complex solution is not a `Q` or `Z` point**: Existence is checked over the declared numeric type; integer-only fields never silently accept fractional fixes.
3. **Multiple valid fixes (`>= 2` candidates) is not failure (`refuted`)**: When more than one repair works, ArchSig returns indexed candidates (`h_...#0, #1, ...`) so you can compare or optimize them.
4. **Zero matching interpretations (`empty_interpretation_fiber`) is not a pass**: If no interpretation branch fits the observed code, ArchSig returns `undetermined` (`proof_scope.vacuously_true_empty_fiber: true`) instead of falsely declaring every branch satisfied.
5. **Model verification is not proof of unmodeled runtime behavior**: `exact_algebraic_model` and `bounded_model_check` certify the modeled rules or bounded state space. After editing real code, still run `archsig diff` and your test suite.

## 5. Three-Way Provenance Separation

To keep unverified guesses separate from hard facts, ArchSig tracks provenance on three independent axes:

| Axis | Where It Lives | Allowed Values & Meaning |
| --- | --- | --- |
| **1. Rule basis** | Why a Law exists | Specification / API contract, explicit team convention, or observed implementation behavior |
| **2. Fact status** | `Origin.mode` | `observed` (read from implementation code), `proposed` (unverified hypothesis or candidate), `specification` (stated in a spec document) |
| **3. Acquisition method** | `Origin.kind` (`--via`) | `static_analysis` (compiler/linter/AST), `runtime_observation` (execution trace/TLC log), `llm_candidate` (LLM code reading), `human_adopted` (confirmed by an engineer) |

Key rules:
- `observed` facts must carry a valid 1-based anchor `@ "rel/path:L1-L2"` pointing to real implementation code under `workspace.root` (never test fixtures or transient logs).
- `proposed` and `specification` facts need either a source anchor or a non-empty `note "..."`.
- Anchors resolve in order `fact > container (subject/update/branch) > origin`. That lets you group facts with the same `(mode, kind)` under one `origin` while giving each fact its own line range.

## 6. Keeping Line Numbers Fresh (`archsig.lock`)

Code moves around as you edit. `archsig.lock` is the single source of truth that checks whether your recorded anchors still match the real files on disk. It is **managed exclusively by the CLI** (`archsig lock` and `archsig record`) and stores canonical schema digests, file SHA-256 hashes, 0-based `byte_span start..end`, and `excerpt_digest`.

| Freshness State | What Happened | Safe Recovery |
| --- | --- | --- |
| `fresh` | All locked schemas and anchored excerpts match disk byte-for-byte | Nothing to do |
| `line_shifted` | The exact excerpt moved uniquely to different line numbers in the same file | Run `archsig lock --relocate` to update `.archmap` and `archsig.lock` atomically |
| `stale_content` | The source text inside the anchored lines changed | Check the diff. Record `v2 extends v1` if behavior changed, or run `archsig lock --rehash --anchor "rel/path:L1-L2"` only if behavior stayed the same |
| `missing_file` | The anchored file was moved or deleted | Re-observe the updated files into a new snapshot |

Plain `archsig lock` never silently overwrites drifted digests. Adding `--locked` forbids any lock edit and exits `65` immediately on drift.

## 7. Standalone by Default & Scope Boundaries

- **No runtime dependencies**: One `archsig` binary and a text editor are all you need—no Python, Node.js, or Java.
- **Works alongside static analyzers**: Feed compiler or linter facts with `--via static_analysis` alongside LLM readings (`--via llm_candidate`), then use `archsig triage` to rank disagreements.
- **Optional TLA+ (TLC) bridge**: Export numeric-guarded `operation`s directly with `archsig tla export` and import TLC logs back with `archsig tla ingest`.
- **What ArchSig does not do**: It does not directly parse or statically analyze your source code (external analyzers, runtime traces, AI agents, or engineers record facts into `.archmap`), does not auto-edit your application code or unit tests, does not profile runtime latency, and does not claim that a model check proves unmodeled runtime behavior.
