---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Concepts & Discipline — ArchSig v0.6.0"
heading: "Concepts & Verification Discipline"
eyebrow: "DOCS // CONCEPTS"
description: "Core concepts of ArchSig v0.6.0: six core terms, three-layer separation, three-valued verdicts (verified/violated/undetermined discipline), provenance separation, and archsig.lock SSOT."
order: 211
llmsLabel: "ArchSig Docs: Concepts & Discipline (EN)"
---

ArchSig separates vocabulary, design rules, and code observations into strict layers so every verification, repair, and composition result remains reproducible, source-anchored, and mathematically sound.

## 1. What ArchSig Computes

From a single self-contained binary and Unified DSL inputs, ArchSig computes six families of engineering analyses:

- **Design-rule & specification verification (`verify`)**: Check whether observed code facts satisfy your rules and pinpoint violations with 1-based source file line ranges and auditable evidence.
- **Incremental verification & next-read planning (`verify` / `plan-obs`)**: When observations are incomplete, ArchSig never guesses—it reports what can be decided now and computes the minimal slots to inspect next.
- **Repair search & design comparison (`solve`)**: Declare what stays fixed (`fix`) and what may change (`allow`) to find valid repairs, inclusion-minimal edit scopes, complete explanations of why a proposed edit fails (`--why-not`), and resilience to future requirements (`--future-req`).
- **Conflict prioritization & alias checks (`triage`)**: Rank disagreements across static analysis, LLM code readings, and specifications via minimal conflict sets (MUS), and test whether cross-service IDs can be safely merged as aliases.
- **Multi-team assembly, PR merging & staged rollouts (`compose`)**: Assemble subsystem models, verify whether concurrent PRs merge cleanly, verify internal refactoring behind a fixed public API, and plan step-bounded migrations.
- **Freshness tracking & edit impact analysis (`lock` / `status` / `diff`)**: Track pure line shifts automatically, narrow down only the rules affected by edited files, and compare verdicts before and after changes.

## 2. Three-Layer Separation & System Flow

ArchSig v0.6.0 uses one strict Unified DSL sharing a single lexical grammar and type system across three orthogonal layers:

1. **Schema layer (`*.atoms`)**: Code-independent vocabulary—entities, fields, enums/algebraic `data` types, ownership (`Owned`), references (`Ref`), directed edges (`arrow`), and cross-model alignments (`align`).
2. **Law layer (`*.law`)**: Architecture and design rules declared exclusively via 7 orthogonal primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`).
3. **Observation layer (`*.archmap`)**: Source-anchored code facts (`subject`, `update`, `remove`, `complete`), disputed hypotheses (`candidate`), multi-interpretation branches (`interpretation`), and black-box I/O logs (`trace`). Observation files can never reference `.law` declarations or inject verdict flags.

```text
User (Policy & Human Gate Approval)
  │
  ▼
AI Agent + Bundled SKILLs  ◄── Target Source Code / Static Analyzers
  │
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

ArchSig keeps its domain vocabulary minimal—six core terms paired with plain engineering meanings:

| Term | Plain Engineering Meaning | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | Single-binary CLI powered by the SHIGURE engine, driving all 16 commands over Unified IR |
| **SHIGURE engine** | Algebraic & constraint solver engine | The Rust implementation of SHIGURE—exact solver for linear, polynomial, integer, and graph constraints |
| **Schema (`*.atoms`)** | Shared vocabulary & types | Code-independent entities, fields, algebraic `data` types, ownership, and cross-model alignments |
| **Atom** | Single observation fact | Source-anchored datum with 1-based line range (`@ "rel/path:L1-L2"`), origin mode, and acquisition method |
| **ArchMap (`*.archmap`)** | Observation snapshot bundle | Observed facts, conflicting `candidate`s, `interpretation` branches, and black-box `trace` tables |
| **Law (`*.law`)** | Architecture & design rules | Declared exclusively via the 7 primitives in `*.law` |

## 4. Three-Valued Verdict Discipline

Every compute command returns one of three primary mathematical verdicts (corresponding to the verified / violated / undetermined discipline):

| CLI Verdict | Exit Code | Status | Mathematical Meaning |
| --- | ---: | --- | --- |
| `established` | `0` | Verified | Rules hold on the observed model, or valid repair / composition / migration candidates were synthesized and independently re-evaluated on the model. |
| `refuted` | `1` | Violated | A rule violation (with 1-based `locations[]`), conflicting candidate set, unsolvable obstruction (with machine-checked `empty_witness`), or source freshness drift was found. |
| `undetermined` | `2` | Undetermined | Missing observations (`missing`), empty interpretation fiber, numeric-guarded operation under `--all-words`, nonlinear rational/integer boundary, or resource limit exceeded. |

An `undetermined` verdict is never a crash or silent fallback: ArchSig never coerces missing observations to `0`, `false`, `[]`, or `none`. Instead, it emits one of 26 exact `UndeterminedCode`s alongside `missing_slots[]` and structured `next_actions[]`.

### Five Non-Confusion Rules

1. **Unobserved (`missing`) is not `0`, `false`, `[]`, or `none`**: Missing facts preserve uncertainty rather than fabricating defaults.
2. **Algebraic/complex solution is not a `Q` or `Z` point**: Rational or integer existence is verified over the declared domain; integer-only fields never silently accept fractional fixes.
3. **Multiple solutions (`>= 2` candidates) is not no solution (`refuted`)**: Non-unique repairs are returned as indexed candidates (`h_...#0, #1, ...`) for selection or optimization.
4. **Empty interpretation fiber (`0` matching branches) is not universally established**: When zero interpretation branches match observations, ArchSig reports `empty_interpretation_fiber` (`undetermined`, `proof_scope.vacuously_true_empty_fiber: true`).
5. **Model re-evaluation is not proof of unmodeled runtime behavior**: `exact_algebraic_model` and `bounded_model_check` certify the modeled equations or bounded state space; real code changes still require `archsig diff` and runtime tests.

## 5. Three-Way Provenance Separation

To prevent mixing unverified guesses with deterministic facts, ArchSig separates provenance along three independent axes:

| Axis | Representation | Allowed Values & Meaning |
| --- | --- | --- |
| **1. Rule basis** | Where the Law comes from | Specification / API contract, explicit design convention, or observed implementation behavior |
| **2. Fact status** | `Origin.mode` | `observed` (measured from target implementation code), `proposed` (unverified hypothesis or candidate), `specification` (stated in specification documents) |
| **3. Acquisition method** | `Origin.kind` (`--via`) | `static_analysis` (compiler/linter/AST), `runtime_observation` (execution trace/TLC log), `llm_candidate` (LLM code reading), `human_adopted` (explicitly confirmed by an engineer) |

Key provenance rules:
- `observed` origins require a valid 1-based source anchor `@ "rel/path:L1-L2"` pointing to target implementation code under `workspace.root` (never test fixtures or transient logs).
- `proposed` and `specification` origins require either a source anchor or a non-empty `note "..."`.
- Anchors resolve with precedence `fact > container (subject/update/branch) > origin`, allowing multiple facts sharing `(mode, kind)` to carry distinct line ranges under one `origin`.

## 6. `archsig.lock` as Source-Freshness SSOT

Source-code anchors are verified against real files through `archsig.lock`, which is **managed exclusively by the CLI** (`archsig lock` and `archsig record`). It stores canonical schema digests, file SHA-256 hashes, 0-based `byte_span start..end`, and `excerpt_digest`.

| Freshness State | Meaning | Safe Recovery |
| --- | --- | --- |
| `fresh` | All locked schemas and anchored excerpts match source files byte-for-byte | No action needed |
| `line_shifted` | Exact excerpt text moved uniquely to another line range in the same file | Run `archsig lock --relocate` to update `.archmap` and `archsig.lock` atomically |
| `stale_content` | Source text at the anchored lines changed | Inspect the diff; record `v2 extends v1` if semantics changed, or run `archsig lock --rehash --anchor "rel/path:L1-L2"` only if semantics are unchanged |
| `missing_file` | Anchored source file no longer exists | Re-observe moved or deleted files into a new snapshot |

Plain `archsig lock` never silently overwrites drifted digests. Passing `--locked` forbids any lock modification and fails fast with exit `65` on drift.

## 7. Standalone Execution & Scope Boundaries

- **Zero external runtime**: The standalone `archsig` binary and a plain text editor suffice—no Python, Node.js, or Java required.
- **Static analyzer cooperation**: Feed deterministic analyzer output with `--via static_analysis` alongside direct code readings (`--via llm_candidate`) and let `archsig triage` rank conflicts.
- **Optional TLA+ (TLC) bridge**: Export numeric-guarded `operation`s directly from Unified IR via `archsig tla export` and ingest TLC logs via `archsig tla ingest`.
- **Out of scope**: Automatically editing target application source code or unit tests, runtime latency profiling, or treating bounded/algebraic model re-evaluation as proof of arbitrary unmodeled runtime behavior.
