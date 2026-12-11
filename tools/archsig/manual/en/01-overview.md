# Chapter 1: Overview & Core Concepts

[Back to Contents](README.md) | [Next: Quickstart ->](02-quickstart.md)

## 1. What ArchSig Computes

**ArchSig** is an AI-native architecture verification CLI powered by the **SHIGURE engine**. From a single self-contained binary and Unified DSL inputs, ArchSig performs:

- **Design-rule verification (`verify`)**: Check invariants against source-anchored observations and report counterexamples with 1-based source file line ranges.
- **Partial evaluation & adaptive observation planning (`verify`, `plan-obs`)**: Determine what holds despite missing facts and identify the minimal next source locations or tests to inspect.
- **Repair & future-requirement synthesis (`solve`)**: Search exact parameter updates (`Q`, `Z`, `Fp(p)`, finite domains), minimal edit scopes, Pareto frontiers, and integer prime-power obstructions while preserving all required invariants.
- **Multi-source conflict triage & alias equivalence (`triage`)**: Pinpoint higher-order conflicts (MUS) across static analysis, LLM readings, and specifications, prioritized for human review.
- **Multi-team assembly, PR merging, visibility completion & staged migration (`compose`)**: Assemble sub-models, merge concurrent change handles, compute minimal additional interface exposure, check boundary-preserving internal replacement, and plan staged rollouts.
- **Freshness verification & impact analysis (`lock`, `status`, `diff`)**: Track line-level provenance via `archsig.lock`, compute exact affected declarations, and compare snapshots with operator-invariant SNF reuse.

## 2. Unified DSL Inputs and Three-Valued Verdicts

ArchSig v0.6.0 replaces all legacy JSON input formats and manual SHA-256 / byte-offset bookkeeping with one strict Unified DSL:

```text
archsig.workspace (root, file list, default snapshot, resource limits)
  + Schema       (*.atoms: shared entities, arrows, data types, alignments)
  + Law          (*.law: 7 orthogonal primitives)
  + Observation  (*.archmap: provenance-tagged facts, candidates, interpretations, traces)
  + Lock         (archsig.lock: CLI-managed canonical digests, SHA-256, byte_span)
     --> 16 CLI commands (Unified IR + automatic backend selection) -->
     archsig.response/1 envelope (established / refuted / undetermined)
```

Every compute result has one of three primary mathematical verdicts:

1. **`established` (exit `0`)**: Rules hold, or valid repair/composition/migration candidates were synthesized and independently re-evaluated on the model.
2. **`refuted` (exit `1`)**: A rule violation, conflicting candidate set, unsolvable obstruction (with machine-checked `empty_witness`), or source freshness drift was found.
3. **`undetermined` (exit `2`)**: Missing observations, empty interpretation fiber, guarded operation under `--all-words`, nonlinear rational/integer boundary, or resource limit exceeded. ArchSig never coerces missing facts to `0` or `false` and instead reports one of 26 exact `UndeterminedCode`s with structured `next_actions[]`.

## 3. Six Core Terms & Provenance Separation

| Term | Plain Engineering Meaning | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | Single-binary CLI powered by the SHIGURE engine, driving all 16 commands over Unified IR |
| **SHIGURE engine** | Algebraic & constraint solver engine | The Rust implementation of SHIGURE (SNF, Gröbner, syzygy, Artin, Chevalley, Hankel, discrete Hodge) |
| **Schema (`*.atoms`)** | Shared vocabulary & types | Code-independent entities, fields, enums/data types, ownership, alignments |
| **Atom** | Single observation fact | Source-anchored datum with origin mode and acquisition kind |
| **ArchMap (`*.archmap`)** | Observation snapshot bundle | Observed facts, conflicting `candidate`s, `interpretation` branches, black-box `trace` tables |
| **Law (`*.law`)** | Architecture & design rules | Declared exclusively via 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) |

Every observation origin separates **fact status** (`mode`: `observed`, `proposed`, `specification`) from **acquisition method** (`via`: `static_analysis`, `runtime_observation`, `llm_candidate`, `human_adopted`).

## 4. Standalone Execution & External Integration

- **Zero external runtime**: The standalone `archsig` executable and plain text editor suffice (no Python, Node.js, or Java required).
- **Static analyzer integration**: Feed deterministic analyzer facts with `--via static_analysis` alongside direct code readings (`--via llm_candidate`) and let `archsig triage` rank conflicts.
- **TLA+ (TLC) round-trip**: Export guarded `operation`s directly from Unified IR via `archsig tla export`, then ingest TLC counterexample or pass logs via `archsig tla ingest` (bounded runs explicitly set `proof_scope.bounded = true`).

## 5. Scope & Non-Goals

- **In scope**: Rule verification, partial evaluation, repair/migration/composition synthesis, conflict triage, freshness & impact tracking, Hankel minimal linear realization, and TLA+ export/ingest.
- **Out of scope**: Automatically editing target application source code or unit tests, runtime latency profiling, or treating bounded/algebraic model re-evaluation as proof of arbitrary unmodeled runtime behavior.
