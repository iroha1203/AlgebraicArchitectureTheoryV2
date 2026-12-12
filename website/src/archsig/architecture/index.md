---
layout: archsig.njk
lang: en
navSection: architecture
docsLayout: true
title: "Architecture — Unified DSL & SHIGURE Engine | ArchSig v0.6.0"
heading: "ArchSig Architecture: Unified DSL & SHIGURE Engine"
eyebrow: "PRODUCT // ARCHITECTURE"
description: "Inside ArchSig v0.6.0: the three-layer architecture separating observation from computation, the Unified DSL (.atoms / .law 7 primitives / .archmap), the Rust SHIGURE engine, archsig.lock SSOT, and undetermined discipline."
order: 202
llmsLabel: "ArchSig Architecture: DSL & Engine (EN)"
---

ArchSig v0.6.0 is designed around a strict separation between **Observation**, **Unified DSL**, and the **Rust SHIGURE Engine**. By keeping language-specific code reading outside the computation core and compiling all inputs into a single mathematical representation, ArchSig stays language-agnostic, deterministic, and synchronized with real source code.

## 1. Three-Layer Architecture

ArchSig operates as a standalone computation core while acting as a pluggable hub between upstream observation tools and downstream formal verification:

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 1: Observation & Pluggable Intake (Language-Specific)             │
│  · Static analyzers, compilers, LSPs, OpenAPI/SQL  ──▶ static_analysis  │
│  · AI Agent semantic reading (6 bundled SKILLs)    ──▶ llm_candidate    │
│  · Human-adopted specs & design rules              ──▶ human_adopted    │
└───────────────────────────────────┬─────────────────────────────────────┘
                                    │ 1-based anchors (@ "path:L1-L2")
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 2: Unified DSL & SSOT Lock (Strict, Language-Agnostic)            │
│  · archsig.workspace  : workspace layout, default snapshot, limits      │
│  · schemas/*.atoms    : Schema (entities, exact types, ownership)       │
│  · laws/*.law         : Law (7 orthogonal architectural primitives)     │
│  · maps/*.archmap     : Observation (facts, candidates, traces, diffs)  │
│  · archsig.lock       : [CLI-managed] SHA-256, byte spans, digests      │
└───────────────────────────────────┬─────────────────────────────────────┘
                                    │ Parser · Type Checker · Lock Resolver
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 3: Rust SHIGURE Engine & Uniform CLI (archsig.response/1)         │
│  · Unified Architecture IR + Automatic Problem Compiler                 │
│  · Exact Backends (3-valued Kleene/MUS, Q/Fp RREF, SNF/CRT, Hodge,     │
│    Gröbner/syzygy/Artin/Chevalley, treewidth DP, Hankel realization)    │
│  · Typed Handles (h_...#0), Auditable Evidence (.archsig/evidence/)     │
│  · Optional Downstream Hub: TLA+ / TLC round-trip (archsig tla)         │
└─────────────────────────────────────────────────────────────────────────┘
```

### Why Separate Observation from Computation?

- **Language- and framework-agnostic by construction**: The Rust binary contains no language-specific parsers. Polyglot repositories (TypeScript, Python, Go, Rust, SQL, OpenAPI) share one Schema and one set of Laws.
- **No conclusion injection**: Observation files record raw facts, values, and references—never pre-judged violation flags or solver matrices. The parser and type checker reject verdict fields in inputs so every conclusion is derived by the SHIGURE engine.
- **Auditable provenance**: Mechanically confirmed facts (`static_analysis`) and semantic code readings (`llm_candidate`) coexist without overwriting each other, enabling exact conflict triage (`archsig triage`).

## 2. Unified DSL (`.atoms`, `.law`, `.archmap`)

ArchSig v0.6.0 uses a single, canonical UTF-8 DSL formatted by `archsig fmt` across all human- and AI-authored inputs. General-purpose formats (JSON, YAML, TOML) are intentionally excluded from inputs, while machine-readable outputs use deterministic canonical JSON (`archsig.response/1`).

| Artifact | Role | Author | Contains | Excluded |
| --- | --- | --- | --- | --- |
| `archsig.workspace` | Workspace config | Human / AI (`init`) | Repo root, file paths, default snapshot, compute limits | Observed values, SHA-256, results |
| `*.atoms` | Schema (vocabulary) | Human / AI | Entities, arrows, algebraic `data`, exact types, ownership | Observed values, verdicts, digests |
| `*.law` | Design rules | Human / AI | The 7 Law primitives (`view` .. `migration`) | Snapshot data, verdict flags, matrices |
| `*.archmap` | Observations | AI (`record`) / Human | Provenance-tagged facts, candidates, aliases, traces, line anchors | Verdicts, covers, SHA-256, byte offsets |
| `archsig.lock` | SSOT & freshness lock | **CLI only** | Canonical schema digests, file SHA-256, resolved UTF-8 byte spans | Manual edits |
| `.archsig/` | Runtime store | **CLI only** | Typed handles (`h_...`), `evidence.json`, cache, file locks | Primary inputs |

### Exact Type System (No Floating-Point Approximation)

The Schema DSL (`*.atoms`) enforces exact algebraic and structural types:

- **Exact scalars**: Integers `Z`, exact rationals `Q` (e.g., `3/2`, `-5/4`), prime finite fields `Fp(p)`, `Bool`, `Text`, `Unit`. Implicit mixing across `Z`, `Q`, and `Fp(p)` is rejected.
- **Structured types**: Algebraic `data` enums, `Ref<E>`, `Owned<E, owner>`, directed `arrow` relations, tuples, `List<T>`, `Set<T>`, `Option<T>`, finite-key `Map<K, V>`, and pure `Fn<(Args) -> Ret>`.

### Seven Orthogonal Law Primitives (`*.law`)

Every architectural property—from billing arithmetic to layered dependencies, multi-PR merges, and staged migrations—is expressed using **7 primitives**:

| Primitive | Purpose | Typical Commands |
| --- | --- | --- |
| `view` | Pure helper functions and derived quantities over Atoms | Used across all rules |
| `expose` | Public API boundaries, observable reads, and observation costs | `verify`, `plan-obs`, `compose` |
| `invariant` | Required (`invariant required`) or advisory rules over states | `verify`, `solve`, `diff` |
| `operation` | Guarded (`when`) state transitions and behavioral updates | `verify`, `tla export`, `solve` |
| `change` | Permitted design edits (`fix`, `allow ... [cost C]`, `goal`, `invertible`) | `solve`, `compose --merge` |
| `correspondence` | Structural mappings and preservation links across modules or services | `compose --assemble`, `verify` |
| `migration` | Multi-phase rollout plans (`phase`, `step`, `bridge`, `max_steps`) | `compose --migrate` |

```archsig
// schemas/layered.atoms
schema Layered version 1 {
  data Layer "architectural tier" {
    Api "HTTP handler tier";
    App "use-case orchestration tier";
    Domain "core domain rules";
    Infra "persistence and I/O";
  }

  entity System "bounded system" {
    version: Z "schema revision";
  }

  entity Module owned by sys: System "owned module" {
    layer: Layer "assigned architectural layer";
  }

  arrow Dependency owned by sys: System "module dependency edge" {
    from: Module;
    to: Module;
  }
}

// laws/layered.law
law ArchitectureRules using Layered {
  view layer_rank(l: Layer): Z = match l {
    Layer.Api => 0; Layer.App => 1; Layer.Domain => 2; Layer.Infra => 3;
  };

  invariant required no_domain_to_infra(s: System) {
    forall d in owned<Dependency>(s).
      layer_rank(d.from.layer) <= layer_rank(d.to.layer)
      and not (d.from.layer == Layer.Domain and d.to.layer == Layer.Infra)
  }

  change reroute(s: System, d: Owned<Dependency, s>, target: Owned<Module, s>) {
    fix d.from;
    allow d.to = target cost 1;
    goal not (d.from.layer == Layer.Domain and d.to'.layer == Layer.Infra);
  }
}
```

## 3. Rust SHIGURE Engine & Automatic Backend Compilation

ArchSig compiles `.atoms`, `.law`, and `.archmap` into a **Unified Architecture IR**. A Problem Compiler inspects the problem's types, coefficient rings, guards, and change counts, verifies applicability conditions, and dispatches automatically to the appropriate mathematical backend inside the standalone Rust binary:

- **Finite relational & 3-valued logic**: Strong Kleene evaluation over partial observations and Minimal Unsatisfiable Subsets (MUS) for conflict triage.
- **Exact linear & integer algebra**: `Q` / `Fp` RREF, integer Smith Normal Form (SNF), prime-power Chinese Remainder Theorem (CRT) obstructions, and discrete Hodge–Laplacian harmonic lower bounds.
- **Polynomial & algebraic geometry**: Multivariate polynomials, Gröbner bases, Rabinowitsch refutation, syzygy modules, Artin quotients, Chevalley constructible images, and safe-state schemes.
- **Graph, sequence & external bridges**: Dependency pathfinding, automatic treewidth DP, Hankel minimal linear realization, and bidirectional TLA+ (TLC) export/ingest for guarded concurrency.

Users and AI agents **never select internal solver backends manually**—they invoke the 16 high-level CLI commands:

| Category | Commands |
| --- | --- |
| **Setup & Maintenance (5)** | `init`, `fmt`, `lock`, `record`, `status` |
| **Compute & Verify (6)** | `verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff` |
| **Inspect & Bridge (3)** | `show`, `explain`, `tla` (`export` / `ingest`) |
| **Information (2)** | `version`, `help` |

Every command emits the same deterministic JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`), issuing typed handles (`h_sol_...`, `h_ver_...`) that chain directly into downstream commands (`archsig verify --on <handle>#0`, `archsig compose --merge`, `archsig plan-obs --from <handle>`) without relying on LLM text parsing between steps.

## 4. Source Code as SSOT & `archsig.lock`

Standalone formal models drift when code changes. ArchSig prevents drift by treating **real source code as the Single Source of Truth (SSOT)**:

- **Human-readable anchors**: Authors and AI agents write `@ "src/billing.ts:1-4"` (1-based line ranges)—never manually computing SHA-256 hashes or UTF-8 byte offsets.
- **CLI-managed `archsig.lock`**: Every `archsig record` or `archsig lock` pins file SHA-256 digests, vocabulary canonical digests, and exact UTF-8 byte spans + excerpt hashes into `archsig.lock`.
- **Test-code exclusion**: Production source code is recorded as `observed`; test harnesses and mocks are excluded so test scaffolding never pollutes architectural models.
- **4-stage freshness recovery**:
  1. Run `archsig status --freshness` and `archsig diff --impact --changed ...` after code edits to detect drifted anchors.
  2. Auto-relocate pure line shifts (`line_shifted`) with `archsig lock --relocate`.
  3. Inspect every content change (`stale_content`) individually: record an incremental snapshot (`v2 --extends v1`) if semantics changed, or rehash only verified unchanged anchors via `archsig lock --rehash --anchor "rel/path:L1-L2"`.
  4. Verify the updated snapshot and compare with `archsig diff v1 v2`.

## 5. Three-Valued Verdict & `undetermined` Discipline

ArchSig enforces a strict **three-valued judgment discipline**—measured zero is never confused with unmeasured (`missing`):

| Verdict | Exit Code | Meaning | Next Step |
| --- | --- | --- | --- |
| **`established`** | `0` | All required Atoms are observed and the selected Laws hold (or feasible candidates were found) with auditable evidence. | Inspect `proof_scope` and chain handles (`verify --on`, `diff`). |
| **`refuted`** | `1` | A concrete violation, conflict, or unsatisfiable constraint was found with 1-based source line ranges. | Inspect with `show --evidence` / `explain`, or search repairs via `solve`. |
| **`undetermined`** | `2` | Required observations are missing, universal domains are incomplete, or the input exceeds applicability/resource bounds. | Run `plan-obs` to get minimal next slots, or review bounds at a `HumanGate`. |

Input and runtime statuses use distinct exit codes (`64` usage, `65` invalid syntax/type, `69` unsupported, `70` internal error, `124`/`130`/`143` interrupted). Every response also records `proof_scope` (such as `exact_algebraic_model` vs. `bounded_model_check`), keeping **model computation**, **source observation fidelity**, and **Lean theorem proofs** transparently separated.

## Where to Go Next

- [Quick Start (First 15 Minutes)](../quickstart/) — Run the billing demo end-to-end
- [6 Bundled SKILLs](../skills/) — Drive the three-layer workflow with AI coding agents and `archsig-visualize`
- [Unified DSL & I/O Reference](../docs/dsl/) — Detailed syntax and `archsig.response/1` schema
- [CLI Command Reference](../docs/cli/) — Flags, exit codes, and `UndeterminedCode` recovery
