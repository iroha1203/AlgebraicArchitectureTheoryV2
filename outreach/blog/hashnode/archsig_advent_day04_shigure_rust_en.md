<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Architecture article (ArchSig Advent Calendar 2026 — Day 4: SHIGURE Engine Part 2 — Pure Rust Architecture)
- Target audience: Rust engineers, compiler/CLI/tooling builders, and software architects curious about how Day 3's "one geometry" is engineered into a reliable single-binary CLI.
- Takeaways:
  1. How Day 3's "one geometry solving five software engineering problems" maps directly onto one Unified Architecture IR, an automatic problem compiler, and a shared coefficient trait in Rust.
  2. Why ArchSig builds its own pure-Rust calculation kernel using `num-bigint`, `num-integer`, and `num-traits`—and where it draws a clean boundary to hand off bounded concurrency checks to TLA+ (TLC).
  3. How local elimination + tree-decomposition merge (Ariadne method) keeps large models scalable, and how 4 safety pillars (strict 3-valued verdicts, 50 limits + TLS/RAII cooperative cancellation, independent re-evaluation, and byte-identical 2-tier caching) keep exact algebra rock-solid in production CLIs.
-->

# SHIGURE Engine (Part 2): Turning "One Geometry" into a Pure-Rust Single-Binary Engine

*How ArchSig v0.6.0 maps one geometric space onto a Unified IR, a problem compiler, and an exact pure-Rust kernel with zero external solvers.*

> **ArchSig Advent Calendar 2026 — Day 4**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**, its calculation engine, and practical workflows. This article stands on its own—even if you haven't read Day 3 (Mathematics).
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

Yesterday on Day 3 (Mathematics), we saw how **one single geometric space** built from design Laws—schemes and stacks—unifies five distinct software engineering problems: repairs and contradiction proofs, integer constraints, resilience to the next small change, multi-PR merging, and infinite operation sequences with partial observation.

Hearing that, you might assume the tool shells out to a heavyweight computer algebra system or an external SMT solver behind the scenes.

Yet the **SHIGURE Engine**—the core of the language-agnostic CLI **ArchSig** (v0.6.0)—uses zero external solvers and zero external runtimes. It ships as a **single pure-Rust binary** whose algebraic core depends solely on arbitrary-precision integers.

Today's question is: **how do you turn Day 3's "one geometry" into a pure-Rust, single-binary CLI that never guesses, never silently hangs, and checks its own answers?** Instead of drowning in line-by-line code listings, we will walk through the eight library crates, the Unified IR and problem compiler that embody that single geometry in code, how local elimination scales across modules, and the four safety pillars that keep exact algebra rock-solid in daily engineering.

---

## 1. Why Pure Rust Instead of Calling an External Solver?

The core calculation crate `archsig-shigure` (roughly 170 source files excluding tests) has just three external dependencies:

```toml
num-bigint = "0.4"
num-integer = "0.1"
num-traits = "0.2"
```

No Z3, no SymPy or Singular, no external linear-algebra crate, and not a single `f64` floating-point calculation. Polynomial rings, Gröbner bases, integer Smith Normal Form (SNF), Čech cochain complexes, and tree-decomposition merges are all implemented in pure Rust.

Why build this from scratch instead of wrapping an existing solver? Four practical requirements drove that call:

1. **Single-binary, zero-runtime distribution**
   No Python, JVM, or native shared libraries to install. The same standalone binary runs identically on developer laptops, CI runners, and AI agent sandboxes.
2. **Strict determinism**
   No drift across solver versions or randomized heuristics. Identical inputs must produce byte-identical verdicts and evidence on every machine.
3. **First-class `undetermined` verdicts and resource budgets**
   Computer algebra inevitably hits coefficient blowup or out-of-scope inputs. Wrapping a black-box solver usually leaves you with an opaque timeout error; owning every inner loop lets the engine report *which* limit, constraint, or unobserved slot stopped the computation—and emit structured `next_actions`.
4. **Verifiable evidence built into the computation**
   Rather than returning a bare "unsatisfiable," the engine extracts checkable certificates directly from the algebra—such as polynomial cofactors showing how rules produce $1 = 0$, or the exact prime-power modulus $\mathbb{Z}/p^\alpha\mathbb{Z}$ blocking an integer repair.

### Drawing a Clean Boundary: What Stays Out of the Engine

Owning the algebraic core does not mean hitting every nail with the same hammer:

- **SHIGURE Engine (pure Rust, self-contained)**: structural invariants, integer/rational/polynomial repairs, change resilience (first-order lifting and higher-order tests), multi-PR gluing, minimal observation planning, and all-word safety for unguarded or finite-control polynomial operations.
- **TLA+ / TLC (optional downstream hub)**: bounded model checking of concurrent state transitions and deadlocks with arbitrary numeric guards (such as `if hp > 10`).

Where uniform finiteness does not hold, the engine draws an explicit boundary, exports `.tla` / `.cfg` directly from the Unified IR, and ingests TLC's counterexamples back as raw facts without manual dual maintenance.

---

## 2. Overall Architecture: One Geometry Reflected as 8 Library Crates and a Single Pipeline

Day 3's mathematical idea—"build one space ${M}$ from your Laws, then solve every problem by changing what you plug into or do with ${M}$"—maps directly onto ArchSig's software architecture: **every command flows through one Unified IR**.

The ArchSig v0.6.0 workspace contains the `archsig` binary package and **eight library crates** under `crates/`. The diagram shows how those libraries share the work.

![ArchSig v0.6.0 Crate Architecture: 8 library crates centered on the Unified IR](../assets/archsig_advent_day04_crates_en.png)

Shared types, the 50 SHIGURE resource limits, and cooperative cancellation live at the bottom in `crates/common`.

The single most important architectural invariant is: **every calculation command (`verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff`, `tla`) starts exclusively from the Unified IR produced by `crates/ir`.** There are no backdoor input formats or per-backend matrix DSLs. That single funnel guarantees that freshness locks, caching, impact analysis, evidence storage, and TLA+ export stay permanently in sync.

### End-to-End Execution of a Command

Running a command like `archsig solve ...` flows through seven deterministic stages:

![7-Stage Command Execution Pipeline: from DSL parsing to independent re-evaluation and structured response](../assets/archsig_advent_day04_pipeline_en.png)

---

## 3. Hiding the Math Behind a Unified IR and Problem Compiler

Even though one geometry powers five very different problems, users never specify "use Gröbner bases here," "run SNF there," or "plug in dual numbers." Two layers hide that machinery: the **Unified Architecture IR** and the **Problem Compiler** (`crates/compiler`).

### The 8 Components of the Unified IR

From the type-checked inputs (`.atoms`, `.law`, `.archmap`) and `archsig.lock`, `crates/ir` builds an immutable Unified IR composed of eight components:

| Component | Responsibility |
| --- | --- |
| **Object Model** | Per-snapshot subjects, `Known` vs. `Missing` fields, ownership hierarchy, and source line anchors |
| **Operation System** | Static classification of operations (unguarded polynomial, guarded transition, finite relation) and traces |
| **Visibility Cover** | Public `expose` boundaries, observation costs, and auto-derived Čech patch covers |
| **Constraint System** | `required` / `optional` invariants, future-requirement parameters, and expression classes |
| **Change Model** | Target fields, search parameters, `fix` locks, `allow` update expressions, and costs |
| **Correspondence & Migration** | Cross-service/version maps, symmetry generators, migration phases, and temporary bridges |
| **Candidate & Interpretation Family** | Multi-source value conflicts, alias candidates, and parametric interpretation branches (strictly separated from confirmed facts) |
| **Bidirectional Dependency Graph** | Fine-grained links between source anchors, fields, Law declarations, and derived nodes |

Centralizing the **Bidirectional Dependency Graph** in the IR pays off immediately: when a single source file changes, `archsig diff --impact` pinpoints only the Law declarations actually affected instead of invalidating the entire workspace.

### Automatic Backend Dispatch

When a user invokes one of the six computation commands (`verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff`), `crates/compiler` inspects **"command × options × expression class"** and dispatches deterministically across **25 internal backends**.

Here is how the exact five problems from Day 3 route automatically out of the Unified IR:

1. **Repairs & contradiction proofs** (`solve` on polynomial constraints) → classified as polynomial and routed to the cofactor-tracking Gröbner basis solver.
2. **Integer constraints & obstructions** (`solve` over `Z`) → classified as integer affine and routed to the integer Smith Normal Form (SNF) solver; if unsolvable, local prime-power diagnosis ($\mathbb{Z}/p^\alpha\mathbb{Z}$) runs automatically.
3. **Resilience to the next small change** (`verify` / `diff` with future-requirement parameters) → routed to dual-number first-order lifting (Jacobian), syzygy checks, and higher-order deformation tests.
4. **Multi-team / multi-PR merging** (`compose`) → uses the IR's visibility cover and symmetry generators to run Čech cochain complexes, cohomology, and holonomy gluing diagnostics.
5. **Infinite operation sequences & partial observation** (`verify --all-words` / `plan-obs`) → unguarded or finite-control polynomial operations enter the maximal safe scheme ascending chain, while unobserved slots route to strong Kleene partial evaluation and minimal hitting sets. Operations with general numeric guards (`if hp > 10`) are statically rejected as out-of-scope, returning `undetermined` with a `next_action` pointing to `archsig tla export`.

Encoding mathematical preconditions directly in the compiler prevents any solver backend from silently running outside its valid domain.

---

## 4. Inside the Pure Rust Algebraic Core & Scaling via Local Elimination

`crates/shigure` is layered cleanly from bottom to top into **Exact Arithmetic → Algebraic Algorithms → Task Solvers**:

![3-Layer Architecture Inside crates/shigure: Exact Arithmetic, Pure Rust Algebraic Algorithms, and Task Solvers](../assets/archsig_advent_day04_shigure_layers_en.png)

At the base, exact arithmetic unifies arbitrary-precision integers $\mathbb{Z}$, reduced-fraction rationals $\mathbb{Q}$, and prime finite fields $\mathbb{F}_p$ behind a **shared coefficient trait**. Day 3's ability to keep the exact same equations while switching the number system (coefficient ring) plugged into them is literally implemented as this Rust trait boundary. On top sits a multivariate polynomial ring with switchable monomial orders (Grevlex for speed, Lex for elimination).

Choosing exact arithmetic over `f64`, however, introduces a classic computer-algebra hazard: **intermediate expression swell**. Even when the final answer is a tiny integer, numerators, denominators, and term counts can explode exponentially midway through Gaussian elimination or Gröbner reduction. That is why bit-length limits (default 16,384 bits) and polynomial term limits (default 16,384 terms) are enforced right at the arithmetic layer.

Above arithmetic, `algebra/` groups into three families:

- **Linear & Integer Core**: rational RREF, integer Smith Normal Form (SNF), and rational halfspace elimination (emitting non-negative combination witnesses when infeasible).
- **Polynomial & Ideal Core**: cofactor-tracking Gröbner bases (over fields and Strong Gröbner bases over $\mathbb{Z}$), invertibility encoding, syzygy computation, prime-power local refutation, and Hensel–Newton lifting.
- **Local Synthesis & Structure Core**: local elimination with tree-decomposition merge (the Ariadne method), Čech cochain complexes with integer cohomology and holonomy, strong Kleene three-valued logic, and minimal linear realization from I/O traces.

### Never Solve the Whole System at Once: Local Elimination + Tree-Decomposition Merge

The biggest threat to scaling exact algebra is variable blowup. Dumping constraints from ten modules into one giant global system collapses fast.

For closed affine repairs spanning multiple patches, the SHIGURE Engine uses **local elimination followed by tree-decomposition merge (the Ariadne method)**:

![Local Elimination + Tree-Decomposition Merge (Ariadne Method): eliminate internal variables per patch, merge along a tree decomposition, and restore in reverse](../assets/archsig_advent_day04_ariadne_merge_en.png)

1. Each patch eliminates its purely internal variables first, leaving a compact **local summary** expressed solely in shared boundary variables.
2. The overlap graph of patches is decomposed into a tree, and summaries are merged bottom-up from leaves to root.
3. Once a global solution is found at the root, the tree is walked back down to reconstruct internal variables for every patch—and the result is independently checked against the original equations.

As a bonus, during minimal-scope optimization (`solve --optimize scope`), the engine extracts all inclusion-minimal repair scopes directly from these summaries via minimal hitting sets **without re-running elimination**. Combined with the second-tier cache below, editing one patch reuses untouched subtrees intact.

---

## 5. Four Safety Pillars That Make Exact Algebra Safe in a Production CLI

Dropping computer algebra straight into a CLI invites three failures: **hanging on blowup, lying on out-of-scope inputs, and returning wrong answers from solver bugs**. ArchSig seals all three with four safety pillars.

### (1) Strict 3-Valued Verdicts (26 `undetermined` Codes) & 5 Non-Conflation Rules

Every verdict is strictly **`established`**, **`refuted`**, or **`undetermined`** (exit code `2`). Across **26 explicit `undetermined` reason codes**—missing observations, nonlinear rational point existence, unbounded search, resource limits, and more—the engine refuses to guess and always attaches the exact reason plus `next_actions`.

It also enforces **five non-conflation rules** throughout the codebase:

1. Never conflate unobserved (`missing`) with `0`, `false`, or empty.
2. Never conflate geometric existence over an algebraic closure with rational ($\mathbb{Q}$) or integer ($\mathbb{Z}$) solutions.
3. Never conflate multiple solutions (non-uniqueness) with no solution (`refuted`).
4. Never conflate an empty interpretation fiber (0 matching branches) with "holds for all interpretations."
5. Never conflate algebraic model re-evaluation with proof of real code execution.

### (2) 50 SHIGURE Resource Limits & Cooperative Cancellation via TLS + RAII

Every known blowup vector is bounded by **50 configurable SHIGURE limits** (via `limit KEY = N;` or `--limit KEY=N`) plus fixed IR safety valves:

- **Algebraic blowup**: Buchberger S-pairs (default 4,096), syzygy pairs (4,096), polynomial terms (16,384)
- **Coefficient swell**: `BigInt` bit length (default 16,384 bits)
- **Combinatorial blowup**: Čech simplices (fixed cap 32,768), safe-scheme word length (default 16), migration graph vertices (default 16)

An interesting Rust engineering detail: threading a ~400-byte limits struct and cancellation handle as function arguments through 170 files of deeply nested algebraic routines would pollute every API and risk costly copies. Instead, ArchSig pushes a shared `Rc` execution context onto a `thread_local!` stack guarded by an RAII `Drop` token. Every inner loop—Gröbner, SNF, syzygy, tree merge, search—checks both limits and signals (`SIGINT` → exit `130`, `SIGTERM` → `143`, `--timeout` → `124`) cooperatively with zero API clutter and safe nesting.

### (3) "Don't Trust the Solver": Independent Re-Evaluation

Complex algebraic reductions and tree merges are subtle; assuming they can never harbor a bug is wishful thinking. ArchSig enforces a second line of defense:

- Every candidate repair assignment is **independently substituted back into the original constraints and re-evaluated**. Marking `verified = true` without running independent re-evaluation is forbidden by design.
- Every `refuted` verdict attaches checkable evidence (such as cofactors or prime-power witnesses).

The output schema explicitly labels this as **algebraic model re-evaluation** (`exact_algebraic_model`), keeping it distinct from running tests and `archsig diff` after patching real source code.

### (4) Byte-Identical 2-Tier Deterministic Caching

Caching is usually treated as a performance feature, yet in a deterministic verifier it is **the easiest way to break reproducibility**—leaking stale freshness metadata or altering JSON output depending on cache hits.

ArchSig uses a **2-tier deterministic cache** under strict invariants:

- **Tier 1 (Command-level content-addressed cache + SNF reuse)**: keyed on the canonical Unified IR digest, arguments, limits, and backend version. Source freshness is deliberately excluded from the key and refreshed onto the envelope on cache hit. In `diff`, unchanged operator matrices also reuse expensive integer SNF factorizations.
- **Tier 2 (Ariadne subgraph DAG cache)**: stores local summaries per patch and merge node keyed by normalized IR subgraph digest.

Crucially, **cache hit/miss statistics are never injected into stdout JSON or evidence files**. Running with warm caches and running with `--no-cache` must produce byte-for-byte identical output, and restored solutions still pass independent re-evaluation.

---

## 6. CLI Ergonomics for AI Agents and CI Pipelines

Two small infrastructure details turn the engine into a smooth building block for agents and CI:

1. **Content-derived handles (`h_...#0`) and offline `explain`**: every verdict and candidate is persisted with a handle ID. Agents can chain `solve` → `diff v1 --on h_...#0` → `tla export --on h_...#0` → `explain h_...#0` without re-encoding intermediate state.
2. **Atomic updates under file locks (`archsig record`)**: batch observations update `.archmap` and `archsig.lock` (1-based line ranges, byte spans, excerpt digests) atomically under an exclusive lock so concurrent agent writes never corrupt workspace state.

---

## Wrapping Up: Practical Use Cases Begin Tomorrow

Over Day 3 and Day 4, we looked at both sides of the SHIGURE Engine:

- **Day 3 (Mathematics)**: how **one single geometry** (space ${M}$ and stacks) built from design Laws solves five core engineering problems simply by changing what number system is plugged in or what operation is applied.
- **Day 4 (Pure Rust Architecture)**: how that one geometry maps directly onto **one Unified IR, an automatic problem compiler, and a shared coefficient trait**, backed by local elimination + tree-decomposition merge and four safety pillars inside a single pure-Rust binary.

With the philosophy (Day 2), mathematics (Day 3), and engine architecture (Day 4) in place, tomorrow's **Day 5 — "[UC 1: Design] Exploring Designs Before Writing Code"** kicks off the practical use-case track, showing how to run ArchSig alongside AI coding agents without hand-writing math or DSLs from scratch.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
