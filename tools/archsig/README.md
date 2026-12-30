# ArchSig v0.6.1

[日本語版はこちら](README.jp.md)

**ArchSig** lets you encode the properties you want to preserve in your software as **Laws**, then computes current consistency and feasible changes from source-code observations.

For full walkthroughs, use cases, and command references, see the [English Manual](manual/en/README.md). To understand how ArchSig and the SHIGURE engine differ from static analysis, formal methods, and Lean theorem proving, see [Why ArchSig?](WHY_ARCHSIG.md).

## Core Capabilities

1. **Verify properties you want to preserve and derive Law-driven QA tests (architecture invariants, production hardening, business specs)** — `archsig verify` / `archsig plan-obs`
   - Check cross-service timeout chains, connection-pool budgets, authorization/security boundaries, state-transition preconditions, public API compatibility boundaries, and IaC + application consistency against observed code facts (**Atoms**).
   - Separate blocking requirements (`invariant required`) from advisory checks or framework development-default gaps (`invariant optional`) via `verify --include-optional` (with the bundled `profile-production-hardening` starter profile).
   - Violations include 1-based source line ranges and auditable evidence. When required observations are missing, ArchSig never guesses—it returns `undetermined` with the minimal observations needed next (`plan-obs`), and derives Evaluator-verified Law-driven QA test specifications and coverage diagnostics (`plan-obs --test-cases` / `--coverage`).
2. **Check multi-PR / concurrent change consistency and compose models** — `archsig compose`
   - Determine whether changes from multiple concurrent PRs, teams, or AI agents can merge without violating preserved properties (`--merge`, optionally scoped via `--law-module`).
   - Also supports assembling independently observed team/service models (`--assemble`), verifying internal replacements behind a fixed public boundary (`--internal-replace`), and validating staged migration plans (`--migrate`).
3. **Search for code repair candidates and verify diffs incrementally** — `archsig solve` / `archsig diff`
   - Declare what must stay fixed and what may change in your Law, and ArchSig computes concrete candidates satisfying all constraints—covering bounded integer difference inequalities, `Q` strict inequalities, multi-subject independent repair (`--each-violating`), structural reuse (`--from`), and minimal linear realization handles.
   - Enumerate solutions (ranking minimal-delta candidates first), optimize scope or cost (`--optimize`), diagnose unsatisfiable constraints or rejected edits (`--diagnose` / `--why-not`), and test future-requirement resilience (`--future-req`).
   - Analyze PR/file impact at line-hunk precision (`diff --impact --changed-diff -` / `--changed -`) and run single-pass incremental re-verification (`verify --from-diff`).
4. **Converge multi-source observations and integrate with TLA+ and static analyzers** — `archsig triage` / `archsig record` / `archsig tla`
   - **Static analysis intake & multi-observer convergence**: Ingest mechanically confirmed facts from compilers, type checkers, or linters as `static_analysis` and block conflicting `llm_candidate` overwrites. Prioritize disagreements (including finite enums and finite `Text` candidates) via `triage`, compare multiple observer snapshots via `triage --compare`, and promote human-confirmed choices to `observed via human_adopted` via `record --adopt`.
   - **TLA+ (TLC) round-trip integration**: Export guarded state transitions and multi-entity / multi-subject concurrent behaviors (`--op`, `--state-constraint`, `--eventually`/`--fairness`, `--from-mapping`) to TLA+ (`archsig tla export`) for bounded model checking with TLC, and ingest pass results, safety/deadlock/liveness counterexample timelines, or `TypeOK` bound-exceeded diagnostics back with provenance (`archsig tla ingest`).

## Key Characteristics (How ArchSig Differs)

- **Language- and framework-agnostic**: By intentionally omitting built-in language parsers and separating observation (existing static analyzers + LLM reading) from the computation core, ArchSig achieves freedom beyond language- or framework-specific boundaries. Multi-language repositories (TypeScript, Python, Go, Rust, etc.) and cross-microservice systems can be verified consistently under the same schemas (**Atom definitions**) and Laws.
- **Fast single-binary Rust CLI with cross-compilation support**: Runs fast as a standalone Rust binary with no external runtime (no Python, Node, or Java required), and cross-compiles cleanly for Linux, macOS, Windows, CI pipelines, and AI agent environments.
- **Expressive Law DSL—model whatever you can write**: The Unified DSL (`*.atoms`, `*.law`, `*.archmap`) provides exact numeric types (`Z`, `Q`, `Fp`), algebraic data types, sets and maps, references and ownership, quantifiers, and conditionals across 7 Law primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`). Rather than being limited to a fixed rule catalog, you can encode any property expressible in the DSL.
- **LLM-assisted code reading captures semantics beyond static analysis**: Through the bundled ArchSig SKILL suite (**7 SKILLs**: `archsig-spec-check`, `archsig-diff-check`, `archsig-design-explore`, `archsig-test-design`, `archsig-visualize`, `archsig-observe`, and `archsig-help`), an AI agent records code usage context, business intent, and implicit assumptions as `llm_candidate` observations. Mechanically confirmed facts (`static_analysis`) and semantic observations can be cross-checked while keeping fact status and acquisition method strictly separated.
- **SHIGURE engine grounded in AAT / SHIGURE**: Consistency checks, repair search, reconstruction, and multi-change composition are computed rigorously by the **SHIGURE engine** (the Rust implementation of **SHIGURE**, the latest edition of AAT incorporating schemes and stacks)—not left to LLM guesswork—with inspectable audit evidence (`evidence`) and no silent approximations.
- **Source code as the Single Source of Truth (SSOT) to prevent model-code drift**: Source code is the SSOT for the current implementation. Observed facts carry exact file line ranges, `archsig.lock` automatically tracks file hashes and freshness, and post-edit impact analysis and re-observation keep the model synchronized with code—preventing the drift common in standalone formal methods. ArchSig also self-hosts its own architectural discipline in `tools/archsig/self_model/`.

| Approach | Primary Strength | How ArchSig Differs |
| --- | --- | --- |
| **Linters / static analyzers** | Mechanical checks of language-specific syntax, types, and single-file static structure | Leave single-file checks to existing linters, ingest their output as `static_analysis`, and use ArchSig for cross-language invariants, coupled repairs, and higher-order multi-PR merging. |
| **Standalone LLM code review** | Flexible code reading and contextual understanding | Split responsibilities: LLMs read semantics while the SHIGURE engine computes exact verdicts, zero-regression repairs, and merges—delivering millisecond deterministic CI, cryptographic audit evidence, and observation-drift convergence. |
| **Standalone formal models** | Rigorous verification of abstract specifications | Treat source code as the SSOT with `archsig.lock` freshness tracking, automatic line-shift relocation, and re-observation—bridging bidirectionally to TLA+ when needed. |

### Full-Lifecycle Coverage: From Everyday Basics to Advanced Computation

ArchSig's strength is covering the **entire software development lifecycle—from everyday spec checks, architecture conventions, PR diff checks, QA test design, and visualization up to advanced architectural computation that linters, `git merge`, and standalone LLM reviews miss**—all on **one unified model (`.atoms` / `.law` / `.archmap`)**. Start small on a daily workflow and grow the same model into coupled repair, multi-PR merging, migration planning, and TLA+ bridging without rewriting specifications.

| Lifecycle Stage | Everyday Basics (Start Here) | Advanced Applications (Full Unified-IR Power) |
| --- | --- | --- |
| **1. Design & Specification** | Encode PRDs, design conventions, and API boundaries (`verify`); plan minimal next reads for missing facts (`plan-obs --from`) | Compare architecture resilience to upcoming requirements before coding (`solve --future-req --compare-law`); audit public boundary sufficiency (`compose --visibility`) |
| **2. Implementation & Refactoring** | Enforce layer/dependency/cap rules, find repair candidates (`solve`, `--each-violating` for multiple independent violating subjects), and compare before/after snapshots (`diff v1 v2`) | Block naive local fixes before coding (`--why-not`) -> synthesize minimal zero-regression patches (`--optimize`); verify boundary-preserving internal swaps (`--internal-replace`); prove integer/local impossibility (`--diagnose`) |
| **3. PR Review & Parallel Dev** | Extract hunk-precise impacted rules (`diff --impact --changed-diff -`), auto-track line shifts (`lock --relocate`), re-verify incrementally (`verify --from-diff`), and converge multi-source/multi-observer disagreements (`triage`, `triage --compare` -> `record --adopt`) | Catch higher-order (3+ branch Borromean) semantic merge conflicts across disjoint PRs (`compose --merge --law-module`); assemble per-team models (`--assemble`) |
| **4. QA & Quality Assurance** | Derive Evaluator-verified boundary, partition, and guard test specs (`plan-obs --test-cases`) and compress PR regression suites (`--from-diff`) | Expose specification coverage blind spots (`--coverage`), prove arbitrary-length operation safety (`verify --all-words`), and run TLA+/TLC round-trips that auto-generate regression tests (`tla export`/`ingest` -> `--from-tla`) |
| **5. Migration & Cross-Boundary Ops** | Visualize Layer 1 code structure + Layer 2+ Law geometry in standalone HTML (`$archsig-visualize`); audit polyglot + IaC (Terraform/K8s) production hardening (`uc12`, `profile-production-hardening` with `verify --include-optional`) | Reject unsafe 1-step cutovers and plan zero-downtime staged rollouts (`compose --migrate`); reconstruct minimal black-box models from traces (`plan-obs --from-trace`) and adaptive question trees (`--interpretation --adaptive`) |

> Feed mechanically confirmed single-file facts from existing linters or type checkers via `static_analysis`, and focus ArchSig Laws on architectural boundaries, coupled invariants, state transitions, and cross-service consistency. Bundled assets `UC-1`..`UC-12` and `profile-production-hardening` reproduce the full spectrum from basics to advanced workflows.

### Scope and Practical Boundaries

- **Production hardening, not CVE fuzzing**: ArchSig continuously audits gaps between your production security baseline and framework development defaults or semantic pitfalls (such as implicit type coercion) with source anchors, rather than replacing upstream CVE fuzzers or dynamic scanners. Split mandatory gates (`required`) from advisories (`optional`) to avoid false-blocking CI.
- **Converging ambiguous semantic readings**: Independent LLM readings can diverge on ambiguous assumptions (e.g., proxy vs. direct HTTP). Ground mechanical facts in `static_analysis`, isolate verdict-flipping slots across observers, and adopt human-confirmed resolutions explicitly.
- **Incremental verification workload fit**: Full `verify` is already fast on small scalar-only models where baseline-loading overhead dominates; incremental workflows shine on heavy pairwise/quantified checks and diff-scoped QA test compression. For concrete modeling and scaling guidelines (such as low-churn snapshot origins), see [Manual Chapter 7 §5](manual/en/07-troubleshooting.md#5-production-modeling--scaling-best-practices).

## Getting Started

### Build from Source

Run from the repository root with a Rust toolchain that supports Rust 2024 edition:

```bash
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig/target/release:$PATH"
archsig version
```

(Omit `--release` for a debug build under `tools/archsig/target/debug`.)

### Recommended: Start with the Bundled SKILLs

For real repositories, the fastest path is to load the bundled ArchSig SKILLs (keeping `skills/_shared/` alongside the SKILL directories) into your AI coding agent and pick the SKILL that fits your task:

- **Not sure where to start?**: [archsig-help](skills/archsig-help/SKILL.md) (read-only advisor that recommends the best SKILL, DSL primitives, and commands)
- **Check code against specs, PRDs, or production hardening profiles**: [archsig-spec-check](skills/archsig-spec-check/SKILL.md)
- **Check a PR or local diff for impact, regressions, and concurrent merges (existing workspace required)**: [archsig-diff-check](skills/archsig-diff-check/SKILL.md)
- **Design Law-driven QA tests, find blind spots, and plan PR/TLC regressions**: [archsig-test-design](skills/archsig-test-design/SKILL.md)
- **Explore zero-regression repairs, Pareto scopes, future resilience, or staged migrations**: [archsig-design-explore](skills/archsig-design-explore/SKILL.md)
- **Visualize how code implements Laws in a standalone HTML (Layer 1 code + Layer 2+ geometry)**: [archsig-visualize](skills/archsig-visualize/SKILL.md)
- **All-in-one (cross-cutting tasks, large modeling, TLA+, all 16 commands)**: [archsig-observe](skills/archsig-observe/SKILL.md)

See [Manual Chapter 3 (Bundled SKILLs)](manual/en/03-bundled-skill.md) for setup and 5 basic-to-advanced prompt templates.

### First Steps with the CLI (Verify, Block Naive Fixes & Synthesize Coupled Repairs)

Try a cross-service timeout policy spanning API gateway, auth, and database layers with **three coupled invariants (`gateway_ms - auth_ms - db_ms == overhead_ms`, `auth_ms <= 200`, and `50 <= db_ms <= 60`)**—covering basic `verify`/`diff` together with blocking a naive local fix *before* coding (`--why-not`) and synthesizing a zero-regression joint repair (`solve`):

```bash
mkdir -p /tmp/archsig-timeout-demo/src
cd /tmp/archsig-timeout-demo

cat <<'EOF' > src/gateway_timeouts.ts
// 3 coupled invariants: gateway_ms - auth_ms - db_ms == overhead_ms, auth_ms <= 200, 50 <= db_ms <= 60
export const TIMEOUTS = { gatewayMs: 1000, authMs: 180, dbMs: 40, overheadMs: 750 };
EOF

# Initialize workspace skeleton
archsig init --name TimeoutDemo --root .
```

Define the schema (`schemas/topology.atoms`), the Law (`laws/topology.law`), an empty ArchMap (`maps/topology.archmap`), and register them in `archsig.workspace`:

```bash
cat <<'EOF' > schemas/topology.atoms
schema ServiceTopology version 1 {
  entity TimeoutChain "cross-service request timeout budget" {
    gateway_ms: Q "API gateway end-to-end deadline in ms";
    auth_ms: Q "auth service call timeout in ms";
    db_ms: Q "database query timeout in ms";
    overhead_ms: Q "gateway serialization and network overhead in ms";
  }
}
EOF

cat <<'EOF' > laws/topology.law
law TimeoutPolicy using ServiceTopology {
  invariant required deadline_budget(t: TimeoutChain) {
    t.gateway_ms - t.auth_ms - t.db_ms == t.overhead_ms
  }

  invariant required auth_sla_cap(t: TimeoutChain) {
    t.auth_ms <= 200
  }

  invariant required db_pool_band(t: TimeoutChain) {
    t.db_ms >= 50 and t.db_ms <= 60
  }

  change retune_timeouts(t: TimeoutChain, da: Q, dd: Q) {
    fix t.gateway_ms;
    fix t.overhead_ms;
    allow t.auth_ms = t.auth_ms + da cost 1;
    allow t.db_ms = t.db_ms + dd cost 2;
  }
}
EOF

cat <<'EOF' > maps/topology.archmap
archmap TopologyObs using ServiceTopology {
}
EOF

cat <<'EOF' > archsig.workspace
workspace TimeoutDemo {
  root ".";
  schemas ["schemas/topology.atoms"];
  laws ["laws/topology.law"];
  maps ["maps/topology.archmap"];
}
EOF
```

Check formatting, record the observed facts (which automatically updates `archsig.lock`), verify all invariants, reject a naive local fix before coding, and synthesize a zero-regression joint repair:

```bash
archsig fmt --check

archsig record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set gateway_ms=1000 --set auth_ms=180 --set db_ms=40 --set overhead_ms=750

# 1. Detect coupled violations (both deadline_budget and db_pool_band fail simultaneously)
archsig verify --snapshot v1 -H

# 2. Test a naive local fix (extending auth_ms to 210ms alone) BEFORE editing code
#    -> fails with exit 1, reporting both auth_sla_cap violation and unresolved db_pool_band
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# 3. Synthesize a joint repair satisfying all three invariants at once (exit 0 + handle)
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H
```

For all 13 practical scenarios—including 3-branch higher-order semantic PR merge conflicts and integer impossibility proofs (`uc11`), Terraform + Kubernetes + TypeScript hardening with diff-scoped QA compression and cross-origin overwrite protection (`uc12`), blocking vs. advisory hardening profiles (`profile-production-hardening` with `verify --include-optional`), TLA+ bridging, and staged migrations—see [Practical Use Cases](manual/en/05-use-cases.md) and `skills/_shared/scripts/verify-assets.sh`.

## Using the Results

Every command returns a deterministic single-line JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`) on `stdout` by default. Pass `-H` / `--human` for a terminal summary or `--format pretty` for indented JSON.

1. **Read the verdict and exit code**:
   - `established` (`0`): The Law holds or feasible candidates were found.
   - `refuted` (`1`): A Law violation, conflict, or unsatisfiable condition was found.
   - `undetermined` (`2`): Required observations are missing or outside the solver's applicability bounds.
   - Other exit codes report input/runtime status: `usage` (`64`), `invalid` (`65`), `unsupported` (`69`), `error` (`70`), and `interrupted` (`124` timeout / `130` SIGINT / `143` SIGTERM).
2. **Inspect the evidence and source location**:
   In the example above, `archsig verify --snapshot v1 -H` exits with `1` (`[REFUTED]`) and pinpoints both `deadline_budget` and `db_pool_band` violations at `src/gateway_timeouts.ts:1-2`. Detailed audit artifacts are saved to `.archsig/evidence/<handle>.json` with tamper verification and can be inspected with:
   ```bash
   archsig show <handle> --evidence
   archsig explain <handle> -H
   ```
3. **Re-verify the joint repair candidate and diff after editing code**:
   `archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H` exits with `0` (`[ESTABLISHED]`), issues a typed result handle (`h_sol_...`), and computes a joint repair (e.g., `auth_ms = 200, db_ms = 50`) that satisfies all three invariants while keeping `gateway_ms` and `overhead_ms` fixed.
   - Re-verify the candidate against all Laws before editing code:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - Apply the chosen fix to `src/gateway_timeouts.ts`, record an incremental snapshot (`v2 extends v1`), and confirm zero regressions:
     ```bash
     archsig record --map maps/topology.archmap --snapshot v2 --extends v1 \
       --origin sa_timeouts_v2 --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
       --subject t1:TimeoutChain --set auth_ms=200 --set db_ms=50

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` reports `invariant_fixed` for both `deadline_budget` and `db_pool_band` with zero regressions.

## Documentation

### Positioning & Background

- [Why ArchSig?](WHY_ARCHSIG.md) ([なぜ ArchSig か？](WHY_ARCHSIG.jp.md)) — How ArchSig and the SHIGURE engine differ from static analysis, formal methods, and Lean theorem proving, and how they work together

### User Manual (English)

- [English Manual Overview](manual/en/README.md) ([日本語マニュアル](manual/ja/README.md))
- [Chapter 1: Overview & Core Concepts](manual/en/01-overview.md)
- [Chapter 2: Quickstart](manual/en/02-quickstart.md)
- [Chapter 3: Using the Bundled SKILLs](manual/en/03-bundled-skill.md)
- [Chapter 4: Inputs, Outputs & How to Read Results](manual/en/04-inputs-and-outputs.md)
- [Chapter 5: Practical Use Cases (13 Workflows)](manual/en/05-use-cases.md)
- [Chapter 6: CLI Command Reference (All 16 Commands)](manual/en/06-cli-and-queries.md)
- [Chapter 7: Troubleshooting, Boundaries & Glossary](manual/en/07-troubleshooting.md)

### Bundled SKILLs

- [archsig-spec-check](skills/archsig-spec-check/SKILL.md) — Spec / PRD / production-hardening compliance check
- [archsig-diff-check](skills/archsig-diff-check/SKILL.md) — PR / local diff impact, regression, and concurrent-merge check (existing workspace required)
- [archsig-test-design](skills/archsig-test-design/SKILL.md) — Law-driven QA test specification derivation, coverage diagnostics, and PR/TLC regression planning
- [archsig-design-explore](skills/archsig-design-explore/SKILL.md) — Zero-regression repair, design alternative, future-resilience, and staged migration exploration
- [archsig-visualize](skills/archsig-visualize/SKILL.md) — Interactive standalone HTML pairing Layer 1 code structure with Layer 2+ architectural geometry
- [archsig-observe](skills/archsig-observe/SKILL.md) — All-in-one integrated SKILL (all 16 commands, TLA+ bridge, large modeling)
- [archsig-help](skills/archsig-help/SKILL.md) — Read-only advisor for SKILL selection, DSL/CLI usage, and troubleshooting
- Shared foundation: `skills/_shared/` (shared references including `advanced-patterns.md`, `verify-assets.sh`, and Unified DSL assets for UC-1..UC-12, `profile-production-hardening`, and negatives; no Python or `jq` required)

## Compatibility

I/O compatibility (Unified DSL, CLI commands, and the `archsig.response/1` output format) is preserved across the **v0.6.x** series. Compatibility is not guaranteed for **v0.7.x** and later.
