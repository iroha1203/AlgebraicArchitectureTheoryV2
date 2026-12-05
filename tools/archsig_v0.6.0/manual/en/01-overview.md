# Chapter 1: Overview & Core Concepts

This chapter explains what ArchSig takes as input and computes, introduces its six core terms, outlines how it works both standalone and as a three-layer hub with existing tools, and defines what is in scope and out of scope.

---

## 1.1 What Is ArchSig?

**ArchSig** is a single-binary architecture verification CLI that checks rules (**Laws**, generalizing specifications, requirements, design conventions, and coding rules) against facts observed from implementation code and computes structured answers for:

- **Rule verification**: Check whether code structure and values satisfy declared Laws, returning concrete counterexamples with source locations when violated.
- **Change planning & repair search**: Find parameter updates, minimal change scopes, and staged migration paths that meet a new goal while preserving existing rules.
- **Freshness checks & impact analysis**: Detect observations invalidated by source file edits and isolate the exact rules and queries that require re-verification.
- **Three-layer hub across existing tools**: Self-contained on its own, yet built to integrate upstream observations (static analyzers and LLM code reading) with prioritized conflict resolution and connect bidirectionally to downstream formal verifiers such as TLA+ (see [Section 1.5](#15-standalone-core--three-layer-hub-architecture)).

ArchSig embeds the algebraic and constraint solver engine **SHIGURE**, powering everything from straightforward rule checks and repairs to parametric solving, multi-PR integration, conflict prioritization, and equivalence analysis. Its computation core is completely independent of programming languages and frameworks.

---

## 1.2 Data Flow & Three-Valued Verdicts

ArchSig accepts **three core inputs** plus one or more runtime **queries**, and returns a **three-valued verdict** for each query:

```text
Schema (Atom definition) + Rules (Law) + Observation snapshot (ArchMap)
    ── Query (check, repair search, impact analysis, conflict prioritization, etc.) ──>
    Verdict (established / refuted + counterexample / undetermined + reason)
```

### The Three Verdicts

| Status code | Meaning | How to read it |
| --- | --- | --- |
| `established` | **Established** | The rule holds (or a valid solution/construction exists) under the supplied inputs and applicability conditions. |
| `refuted` | **Refuted (violation detected)** | A rule violation or unsatisfiability is proved. ArchSig returns concrete counterexamples or a machine-checked unsatisfiability certificate. |
| `undetermined` | **Undetermined** | ArchSig withheld a verdict due to missing observations, a resource limit, or a construct outside the solver's decidable scope. It never silently approximates; it always returns explicit reason codes. |

> **Note**: `undetermined` is a normal, informative output rather than a crash. Use its reason codes to identify which source facts to observe next or which parameters to adjust.

---

## 1.3 The Six Core Terms

You only need six ArchSig-specific terms to work with the entire toolset:

| Core term | Standard engineering equivalent | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | The CLI binary that validates inputs and computes checks, repairs, impact scopes, and prioritized conflict reviews. |
| **SHIGURE** | Algebraic & constraint solver engine | The built-in solver engine handling parametric repair, conflict prioritization, equivalence analysis, multi-change integration, and staged migration checks. |
| **Atom definition** | Schema (vocabulary definition) | Shared schema defining what facts can be observed from code, along with their types and meanings (`archsig.atom-definition/1`). |
| **Atom** | Observed fact | A single raw fact about code, paired with its source location (file and UTF-8 byte span) and acquisition method. |
| **ArchMap** | Observation snapshot | A JSON snapshot containing observed facts (Atoms) and unverified conflict candidates collected from target code (`archsig.archmap/2`). |
| **Law** | Rule (specs, requirements, conventions & allowed changes) | A DSL file generalizing specifications, requirements, design/coding conventions, invariants, and allowed change operations (`archsig.law/2`). |

### Responsibility Boundaries of the Three Core Inputs

- **Atom definition** manages shared vocabulary and types independently. Multiple Laws and ArchMaps can reference the same vocabulary pinned by its SHA-256 digest.
- **Law** declares what must be preserved and what may change, independent of specific code snapshots or observed values.
- **ArchMap** stores only raw facts observed from source code. **Never inject computed conclusions (such as "violation = true" or "obstruction") into inputs.** ArchSig always derives verdicts from the Law and raw Atoms.

---

## 1.4 Three-Way Provenance Separation

ArchSig separates three distinct provenance axes so assumptions and facts never get mixed up:

| Axis | Standard term | Values & meaning |
| --- | --- | --- |
| 1. Basis of a rule | **Rule basis** | Whether a Law comes from a **specification / requirement**, a **design / coding convention**, or **implementation behavior**. |
| 2. Status of a fact | **Fact category** (`Origin.mode`) | `observed` (observed from implementation code), `proposed` (unverified proposal or hypothesis), or `specification` (stated in specification documents). |
| 3. How a fact was obtained | **Acquisition method** (`Origin.kind`) | `static_analysis` (compiler / type checker / linter / AST), `runtime_observation` (execution or model-checker observation), `llm_candidate` (LLM reading candidate), or `human_adopted` (confirmed and adopted by a human). |

This separation ensures an unverified LLM hypothesis (`proposed` + `llm_candidate`) is never silently promoted to an established implementation fact (`observed` + `static_analysis` or `human_adopted`).

---

## 1.5 Standalone Core & Three-Layer Hub Architecture

ArchSig is **fully self-contained on its own**, while also acting as a **three-layer hub** connecting upstream static analyzers and downstream formal verification tools:

```text
[Upstream: Observation Layer (optional, pluggable)]
  ├─ Existing static analysis tools (compilers, type checkers, linters, LSP)
  │    → Import mechanically verified facts with Origin.kind = "static_analysis"
  └─ AI agent + bundled SKILL (LLM code reading)
       → Fill in specification intent, usage context, Laws, and "llm_candidate" entries
           │
           ▼
[Core: ArchSig + SHIGURE (standalone, language-agnostic)]
  - Rule verification, mismatch detection, repair/design search, impact analysis, re-verification
  - When multiple sources are supplied, computes conflict prioritization and minimal support sets
           │
           ▼
[Downstream: Specialized Verification Layer (optional, pluggable)]
  └─ Bidirectional bridge with TLA+ (TLC)
       - ArchSig -> TLA+: Export states, actions, and invariants to .tla/.cfg + mapping (tla export)
       - TLA+ -> ArchSig: Ingest TLC results and counterexample traces back into ArchMap (tla ingest)
```

Even without external static analyzers or TLA+ installed, ArchSig plus its bundled SKILL covers the entire workflow end to end.

---

## 1.6 Scope & Boundaries

To use ArchSig effectively, keep a clear boundary between what it covers and what belongs to other tools:

| Area | Policy |
| --- | --- |
| **Observation target** | **Structure and usage context of implementation code** (operations, data, state updates, call graphs, dependencies). Meaning is determined by how an operation or value is used in context, not by identifier names alone. |
| **Test code** | **Excluded from implementation observation** so test mocks and assertions do not pollute structural facts. |
| **Runtime behavior** | Runtime race conditions, I/O latency, throughput, and memory profiling are outside ArchSig's standalone scope. Use the TLA+ bridge for concurrency/deadlock checks, and standard tests/profilers for runtime performance. |
| **Source code as ground truth** | Current implementation code is always the ground truth. After editing code, re-observe and re-verify instead of reusing stale verdicts. |
| **Division of guarantees** | **ArchSig** guarantees that conclusions are mathematically derived from the three supplied inputs. **The observation side (bundled SKILL, static analyzers, humans)** is responsible for ensuring ArchMap and Law faithfully reflect the codebase and specifications. |
| **Model re-evaluation vs. real code** | `reevaluation.scope: "mathematical_model_reevaluation"` confirms consistency inside the mathematical model; it is not a proof that edited code works at runtime. Always apply changes to real code, run builds/tests, and re-verify with `reobserve` on the new revision. |

---

[Index](README.md) | Next: [Chapter 2: Quickstart](02-quickstart.md)
