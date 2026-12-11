# Chapter 1: Overview & Core Concepts

[Back to Contents](README.md) | [Next: Quickstart ->](02-quickstart.md)

## 1. What ArchSig Computes

**ArchSig** is an AI-native architecture verification CLI powered by the **SHIGURE engine**. From a single self-contained binary and Unified DSL inputs, ArchSig performs:

- **Design-rule & specification verification (`verify`)**: Check whether code observations satisfy your rules and pinpoint violations with 1-based source file line ranges and auditable evidence.
- **Incremental verification & next-read planning (`verify` / `plan-obs`)**: Even with missing observations, ArchSig never guesses—it reports what can be decided now and the minimal places to inspect next.
- **Repair search & design comparison (`solve`)**: Declare what stays fixed and what may change to find valid fixes, minimal edit scopes, reasons why a proposed edit fails, and resilience to future requirements.
- **Conflict prioritization & alias checks (`triage`)**: Rank disagreements across static analysis, LLM readings, and specifications so engineers inspect the highest-leverage lines first, and test whether cross-service IDs can be safely treated as aliases.
- **Multi-team assembly, PR merging & staged rollouts (`compose`)**: Assemble subsystem models, check whether concurrent PRs merge cleanly, verify internal refactoring behind a fixed public API, and plan step-bounded migrations.
- **Freshness tracking & edit impact analysis (`lock` / `status` / `diff`)**: Track source line shifts automatically, narrow down only the rules affected by edited files, and compare verdicts before and after changes.

## 2. Overall Architecture and Three-Valued Verdicts

ArchSig v0.6.0 uses one strict Unified DSL for all inputs, sharing a single lexical grammar and type system. The diagram below summarizes how users, AI agents, source code, Unified DSL files, the ArchSig CLI (SHIGURE engine), TLA+ integration, and outputs connect:

```mermaid
flowchart TD
  User["User (Policy & Human Gate Approval)"] --> Agent["AI Agent + Bundled SKILLs"]
  Src["Target Source Code / Static Analyzers"] --> Agent
  Agent --> DSL["Unified DSL (.atoms / .law / .archmap / .lock)"]
  DSL --> IR

  subgraph Core["ArchSig CLI"]
    direction LR
    IR["Unified IR & Type Check"] --> Shigure["SHIGURE Engine"]
  end

  Shigure --> Out["Output (archsig.response/1, Evidence & next_actions)"]
  Shigure -. "tla export / ingest" .-> TLA["TLA+ / TLC (Optional Bridge)"]
```

Following `next_actions`, the AI agent iterates on follow-up observations or checks and pauses at the four human decision gates for user approval.

Every compute result has one of three primary mathematical verdicts:

1. **`established` (exit `0`)**: Rules hold, or valid repair/composition/migration candidates were synthesized and independently re-evaluated on the model.
2. **`refuted` (exit `1`)**: A rule violation, conflicting candidate set, unsolvable obstruction (with machine-checked `empty_witness`), or source freshness drift was found.
3. **`undetermined` (exit `2`)**: Missing observations, empty interpretation fiber, guarded operation under `--all-words`, nonlinear rational/integer boundary, or resource limit exceeded. ArchSig never coerces missing facts to `0` or `false` and instead reports one of 26 exact `UndeterminedCode`s with structured `next_actions[]`.

## 3. Six Core Terms & Provenance Separation

| Term | Plain Engineering Meaning | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | Single-binary CLI powered by the SHIGURE engine, driving all 16 commands over Unified IR |
| **SHIGURE engine** | Algebraic & constraint solver engine | The Rust implementation of SHIGURE (exact solver for linear, polynomial, integer, and graph constraints) |
| **Schema (`*.atoms`)** | Shared vocabulary & types | Code-independent entities, fields, enums/data types, ownership, and cross-model alignments |
| **Atom** | Single observation fact | Source-anchored datum with origin mode and acquisition kind |
| **ArchMap (`*.archmap`)** | Observation snapshot bundle | Observed facts, conflicting `candidate`s, `interpretation` branches, black-box `trace` tables |
| **Law (`*.law`)** | Architecture & design rules | Declared exclusively via 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) |

Every observation origin separates **fact status** (`mode`: `observed`, `proposed`, `specification`) from **acquisition method** (`via`: `static_analysis`, `runtime_observation`, `llm_candidate`, `human_adopted`).

## 4. Standalone Execution & External Integration

- **Zero external runtime**: The standalone `archsig` executable and plain text editor suffice (no Python, Node.js, or Java required).
- **Static analyzer integration**: Feed deterministic analyzer facts with `--via static_analysis` alongside direct code readings (`--via llm_candidate`) and let `archsig triage` rank conflicts.
- **TLA+ (TLC) round-trip**: Export guarded `operation`s directly from Unified IR via `archsig tla export`, then ingest TLC counterexample or pass logs via `archsig tla ingest` (bounded runs explicitly set `proof_scope.bounded = true`).

## 5. Scope & Non-Goals

- **In scope**: Rule verification, incremental verification with missing facts, repair search and design comparison, conflict prioritization, team assembly, PR merging, staged rollouts, trace-based model reconstruction, TLA+ export/ingest, and freshness/impact tracking.
- **Out of scope**: Automatically editing target application source code or unit tests, runtime latency profiling, or treating bounded/algebraic model re-evaluation as proof of arbitrary unmodeled runtime behavior.
