<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Practical (release announcement, feature summary, empirical benchmarks, getting started)
- Target audience: Software engineers and architects working with parallel AI coding agents, PR CI, QA test design, and production security baselines. Stands on its own for first-time readers.
- Takeaways:
  1. Four major upgrades in ArchSig v0.6.1: Law-driven QA test design (+ 7th SKILL), parallel AI development & diff CI, expanded SHIGURE solver + black-box reconstruction, and 6-way TLA+ bridge.
  2. Primary benchmark evidence answering "Isn't a frontier LLM enough?" across 75 controlled runs, 50 real commits on honojs/hono, 100 mutation/refactor trials, OSS baseline audits, and 5,000-subject scaling.
  3. Zero-migration compatibility from v0.6.0, macOS Apple Silicon archive transition, and fast ways to get started.

Hashnode publishing settings (docs/website/OUTREACH.md Section 2 & 7)
- Canonical URL (REQUIRED): https://iroha1203.dev/outreach/blog/archsig-v0-6-1/
- Title: ArchSig v0.6.1 Released! Happy New Year 2027!
- Subtitle: Law-driven QA test design, parallel AI development and incremental PR audits, an expanded SHIGURE solver, and a 6-way TLA+ bridge, backed by LLM and real-OSS benchmarks.
- Cover image: website/src/assets/outreach/archsig_v061_cover.jpg (https://iroha1203.dev/assets/outreach/archsig_v061_cover.jpg)
- Suggested slug: archsig-v0-6-1-released
- Suggested tags: archsig, rust, software-architecture, formal-methods, ai
-->

# ArchSig v0.6.1 Released! Happy New Year 2027!

*Law-driven QA test design, parallel AI development and incremental PR audits, an expanded SHIGURE solver, and a 6-way TLA+ bridge, backed by LLM and real-OSS benchmarks.*

> Originally published at [iroha1203.dev/outreach/blog/archsig-v0-6-1/](https://iroha1203.dev/outreach/blog/archsig-v0-6-1/) (Japanese version: [iroha1203.dev/ja/outreach/blog/archsig-v0-6-1/](https://iroha1203.dev/ja/outreach/blog/archsig-v0-6-1/)).

Happy New Year 2027! To kick off the year, **ArchSig v0.6.1** is out today, January 1, with prebuilt binaries across four platforms.

---

## 1. Introduction — Polished for Everyday Practice

**ArchSig** is a single-binary Rust CLI that lets you write the properties your software must preserve as **Laws (design rules)** and compute consistency checks, minimal repairs, and multi-PR mergeability from observed code facts (**Atoms** recorded in an **ArchMap**). Static analyzers and AI agents handle reading code, while the **SHIGURE engine** (an exact algebraic and constraint solver) handles every judgment deterministically.

In v0.6.1, the Unified DSL (`*.atoms` / `*.law` / `*.archmap`), all 16 CLI commands, and the `archsig.response/1` JSON format stay 100% backward compatible. On top of that stable interface, this release polishes ArchSig for parallel AI-agent development, daily PR reviews, QA test design, and production security-baseline audits.

| Dimension | v0.6.0 (2026-12-12) | v0.6.1 (Released 2027-01-01) |
| --- | --- | --- |
| Unified DSL, 16 CLI commands, JSON format | `archsig.response/1` (`archsig/0.6.0`) | **Fully backward compatible** (existing workspaces need no migration) |
| Bundled AI agent SKILLs | 6 SKILLs | **7 SKILLs** (adds `archsig-test-design` for Law-driven QA) |
| Everyday workflows | Core verification, repair, merge, and observation planning | **Law-driven QA, parallel AI PRs & diff CI, security-baseline profiles, multi-agent convergence, 6-way TLA+ bridge** |
| Evaluation & benchmarks | Initial validation | **75-run frontier-LLM comparison, real-OSS audits, 50-commit CI replay, 5,000-subject scaling** |

---

## 2. Four Major Upgrades in ArchSig v0.6.1

### 1. Law-Driven QA Test Design and a 7-SKILL Bundle

Writing invariants in a Law and then writing boundary test specs again by hand duplicates work and invites drift. In v0.6.1, the same Law generates verified QA test specifications directly.

- **Boundary, partition, and guard test specs (`plan-obs --test-cases`)**: Derives concrete test specifications from your invariants and guarded operations, verifying every generated case with the internal evaluator.
- **Specification coverage gap analysis (`plan-obs --coverage`)**: Pinpoints edge cases and behaviors that your current observations or tests do not yet distinguish.
- **Regression specs from PR diffs and TLC counterexamples (`--from-diff` / `--from-tla`)**: Shrinks regression suites down to rules affected by a PR, or converts TLA+ (TLC) counterexample traces straight into regression test specs.

```sh
# Derive evaluator-verified QA test specs and check coverage gaps from the same Law
archsig plan-obs --test-cases --snapshot v1 -H
archsig plan-obs --coverage --snapshot v1 -H
```

A dedicated **`archsig-test-design`** SKILL joins the bundle as well, bringing the included AI agent suite to 7 SKILLs.

### 2. Parallel AI Development, Everyday PR CI, and Production Security Audits

When multiple AI agents and engineers work on separate branches at the same time, changes that pass in isolation can still clash at merge time, diverge in how AI agents read ambiguous code, or flood CI with noise. v0.6.1 adds five capabilities for these workflows.

- **Changed-line impact analysis and single-pass incremental CI**: Pipe `git diff -U0` directly into `diff --impact --changed-diff -`, then re-verify only the impacted scope in one pass with `verify --from-diff --baseline`.
- **Safe merging for parallel branches (`compose --merge --law-module`)**: Check concurrent PRs against a shared base Law module without tangling unrelated per-PR target rules.
- **Static-analysis overwrite protection**: Conflicting `llm_candidate` writes are automatically blocked from silently overwriting facts established by `static_analysis`.
- **Converging multiple AI readings (`triage --compare` / `record --adopt`)**: When independent observer snapshots disagree, verdict-flipping slots surface first (including finite `Text` candidates), and human decisions can be promoted explicitly to `human_adopted`.
- **Blocking vs. advisory separation for production security baselines**: Separate mandatory rules (`invariant required`) from recommended checks and framework dev-default warnings (`invariant optional`) via `verify --include-optional`, backed by a bundled production-security starter profile.

```sh
# Extract impacted rules at changed-line precision and run single-pass incremental re-verification
git diff -U0 origin/main...HEAD | archsig diff --impact --changed-diff - -H
archsig verify --snapshot v2 --from-diff --baseline <h_ver_base> --include-optional -H
```

### 3. Expanded SHIGURE Solver and Black-Box Reconstruction

Without changing a single token of the Unified DSL grammar, v0.6.1 broadens what the SHIGURE engine can solve and reuse.

- **Broader exact constraint solving**: Adds bounded integer and difference-inequality solving, strict inequalities over rationals `Q` (`<`, `>`, `!=`), and conditional specialization.
- **Multi-subject batch repair and handle reuse**: Adds `solve --each-violating` for independent repairs across multiple violating subjects and `solve --from <HANDLE>` to reuse structure from prior handles, along with automatic switching for local elimination.
- **Black-box reconstruction and adaptive questioning**: Recovers minimal linear models from input/output execution logs with Hankel prediction (`plan-obs --from-trace`), and builds cost-optimal adaptive decision trees to separate competing interpretations (`plan-obs --interpretation --adaptive`).

### 4. Strengthened Bidirectional TLA+ (TLC) Bridge

For concurrency races, deadlocks, and liveness properties where state-space exploration shines, ArchSig generates TLA+ specifications automatically and ingests TLC outcomes back into the workspace. v0.6.1 strengthens this loop in three ways.

- **Multi-entity, multi-subject guarded transitions**: Extends `tla export` with `--op`, `--state-constraint`, `--eventually` / `--fairness`, and `--from-mapping`.
- **Six-way TLC outcome classification with tamper checks**: `tla ingest` classifies runs into pass, safety violation, deadlock, liveness violation, `TypeOK` bound exceeded, and runtime/parse error, while cryptographically checking mapping files for tampering.
- **Counterexamples straight into QA tests**: Ingested TLC counterexamples feed directly into `plan-obs --test-cases --from-tla` to generate reproducible regression test specs.

---

## 3. Large-Scale Evaluation & Benchmarks — Answering "Isn't a Frontier LLM Enough?" With Primary Data

Can a 2026 frontier reasoning LLM already read code and fix architectural bugs on its own, without a dedicated mathematical engine? I tested that question directly on `ArchSig v0.6.1` release builds (Linux x86_64, 4 vCPU).

### 3.1 Comparing Against a Frontier LLM (75 Isolated Runs): Six Practical Differences

Across 75 isolated runs against an unweakened 2026 frontier reasoning model, I tested coupled repairs, multi-language rules, impossible specs, and 3- to 4-way parallel PRs, grading the final source files directly with independent tests. **On one-shot, self-contained tasks, the standalone frontier LLM also reached 100% accuracy.**

Once you look at ongoing development and CI, however, six structural differences stand out in the same experiments:

| # | Area | Standalone Frontier LLM / Ad-Hoc Scripts | ArchSig v0.6.1 | Measured Difference |
| ---: | --- | --- | --- | --- |
| 1 | CI speed & marginal cost | 45–110 s / run (paid inference API) | 19.3–27.6 ms / run (zero marginal API cost) | **~1,800×–4,000× faster, zero-cost CI** |
| 2 | Saved audit trail & repeatability | 0 / 27 runs (ephemeral prose, non-deterministic) | 27 / 27 runs (tamper-checked `evidence.json`, identical output) | **Auditability 0% → 100%** |
| 3 | Files read on larger repos (30-file audit) | Must scan all 30 files | One `verify` call (27.6 ms) pinpoints the 3 violating files | **90.0% fewer files read** |
| 4 | Reusing one model across 7 tasks | 371 cumulative lines, code-drift checks 0 / 10 | One 45-line model for all 7 tasks, drift caught 10 / 10, shifts tracked 5 / 5 | **87.9% less spec code (breaks even at task 2)** |
| 5 | Safety under 30% AI reading errors (1,200 trials) | LLM-only: false "all clear" 32.5% (26 / 80) | Static facts + overwrite guard + triage: 1.25% (1 / 80) | **96.2% fewer false passes** |
| 6 | Ongoing CI & QA compression (25 commits) | Re-read code and re-run full suites | 0 manual lock updates, line shifts tracked 12 / 12, QA tests 108 → 9 | **Zero maintenance tax, 91.7% QA reduction** |

Item 4 (reusing one model across 7 tasks) delivers the clearest day-to-day payoff. On a two-file billing module, running seven engineering tasks in sequence (verification, explanation, minimal repair, root-cause diagnosis, parallel PR merge, 40 QA test specs, and TLA+ export) took 371 cumulative lines of bespoke scripts. ArchSig ran all seven from **one 45-line model**, breaking even by task 2 and cutting total spec code by **87.9%** by task 7. Across 10 subsequent source edits, the ad-hoc scripts caught zero drifts, whereas ArchSig caught 10 / 10 edits and automatically tracked 5 / 5 pure line shifts.

![Reusing one 45-line unified ArchSig model vs. 371 cumulative lines of ad-hoc scripts across 7 tasks](../assets/archsig_v061_amortization_en.png)

### 3.2 Real-World OSS and Real Git History Results

I also evaluated v0.6.1 against popular open-source repositories and real commit histories across five scenarios.

- **50 consecutive real commits on `honojs/hono`** (v5.0.2–v5.0.6, 10 production files tracked): Every commit finished under 0.1 seconds (median **53.87 ms**, max **98.17 ms**). **80.0% (40 / 50)** passed automatically with zero re-observation, and the remaining 10 were genuine edits inside tracked lines. False blocks were **0 / 50**, incremental and full checks matched **50 / 50**, and diff-scoped QA specs shrank from 1,800 down to **177 (-90.2%)**.
- **50 injected bugs vs. 50 safe refactors (100 runs)**: Across a 4-file polyglot setup (YAML + Python + TypeScript, 10 rules), ArchSig caught **50 / 50 injected bugs (zero misses)** and passed **50 / 50 behavior-preserving refactors (zero false alarms)**, automatically tracking **30 / 30** line shifts at an average runtime of **42.95 ms**.
- **Keeping multiple AI readings consistent (6 codebases × 3 roles = 18 independent runs)**: Running independent Security, Backend, and QA prompts over the same codebases caused **real verdict flips in 1 of 6 codebases** on ambiguous assumptions such as `hono` CORS/CSRF handling and `flask` TLS-proxy deployment (semantic Fleiss' κ = 0.778). Adding the static-analysis overwrite guard (blocking 12 / 12 conflicting writes) plus one round of `triage` converged all runs to **6 / 6 unanimous verdicts (κ = 1.000)**.
- **Auditing popular OSS with pre-fixed rules (`flask`, `hono`, `zod`)**: Twenty-seven rules written from public RFC and OWASP specs were locked before reading the target source code. Checks averaged **11.82 ms**, generated 62 boundary test specs, and flagged 8 findings: **7 / 8 (87.5%)** surfaced real production-baseline gaps or well-known pitfalls (Flask's local-dev defaults, Hono's wildcard `cors()` default, and **Zod's `z.coerce.boolean()` footgun where `"false"` and `"0"` evaluate to `true`**), while **1 / 8 (12.5%)** was a false alarm from an overly strict length cap on `z.string()`.
- **Onboarding time from scratch**: Starting from three unmodeled repositories (Python, TypeScript, and a polyglot YAML + Python + TypeScript stack) with only a one-page `PRD.md`, AI agents completed setup, lock checks, detection of planted cross-file violations, and 30 QA test specs in an average of **2.5 minutes (147.7 s; range 114.8–205.9 s)**.

### 3.3 Large-Model Speed and Practical Boundaries

The final `v0.6.1` release binary (938 tests passing) was benchmarked on workspaces with hundreds to thousands of entities:

| Benchmark (`v0.6.1` Final Binary) | Scale | Cold Latency | Peak Memory | Repeatability / Notes |
| --- | --- | ---: | ---: | --- |
| Medium workspace | 500 subjects (2,500 atoms) | **63.6 ms** | **14.16 MiB** | 100% SHA-256 identical across `--jobs 1/2/4` and cache modes |
| Large workspace | 5,000 subjects (25,000 atoms) | **582.6 ms** | **63.02 MiB** | Sub-second and under 64 MiB at 25,000 items |
| Heavy pairwise incremental check | 24,500 pair comparisons | **1.54× faster** | — | Across 900–24,500 pairs, incremental wins past 3,200 pairs and reaches up to **2.14×** (233.1 ms → 108.8 ms) |

![Heavy pairwise incremental speedup curve and false-pass reduction under 30% AI reading noise](../assets/archsig_v061_benchmarks_en.png)

Two practical boundaries stood out in these experiments:

1. **Continuous baseline auditing, not zero-day CVE fuzzing**: The OSS audit found zero upstream zero-day CVEs. ArchSig is strongest when continuously checking the gap between *your* production security or architecture baseline and framework defaults or cross-file configuration changes, using `required` vs. `optional` separation to keep CI signal clean.
2. **Where incremental verification pays off**: On small workspaces with simple numeric rules, full Rust verification already finishes in a few to a few dozen milliseconds, so baseline-loading overhead (~9 ms) dominates incremental runs. Incremental workflows pay off clearly on heavier pairwise rules (above ~3,200 pair comparisons) and diff-scoped QA test compression (~90% reduction).

---

## 4. Compatibility, Downloads, and Getting Started

### Compatibility and macOS Packaging Change

- **Seamless upgrade from v0.6.0**: No breaking changes. Existing workspaces, DSL files, and `archsig.lock` work as-is.
- **macOS archive change**: Starting with v0.6.1, macOS release archives target Apple Silicon (`archsig-v0.6.1-macos-arm64.tar.gz`) instead of `macos-universal`. Update any automated download scripts accordingly. Intel macOS (`x86_64-apple-darwin`) users can still build from source with `cargo build --manifest-path tools/archsig/Cargo.toml --release --locked`.

### Prebuilt Archives (Zero External Runtimes)

Download self-contained binaries from GitHub Releases. No Python, Node.js, or Java runtime is required; each archive bundles `bin/archsig` (`bin/archsig.exe` on Windows), all 7 AI agent SKILLs (`skills/`), and English and Japanese user manuals (`manual/`).

- **ArchSig v0.6.1 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.1

| Platform | Archive |
| --- | --- |
| macOS (Apple Silicon / arm64) | `archsig-v0.6.1-macos-arm64.tar.gz` |
| Linux x86_64 | `archsig-v0.6.1-linux-x86_64.tar.gz` |
| Linux arm64 | `archsig-v0.6.1-linux-arm64.tar.gz` |
| Windows x86_64 | `archsig-v0.6.1-windows-x86_64.zip` |

### Two Fast Ways to Try It

1. **Try on a real repository (~2–3 minutes with the bundled 7 SKILLs)**:
   Copy `skills/_shared/` and `skills/archsig-*` into your AI coding agent's skills directory (Claude Code, Codex, Cursor, Antigravity, etc.). Start with read-only **`archsig-help`**, run a baseline check with **`archsig-spec-check`**, or derive QA specs with **`archsig-test-design`** ([Bundled AI SKILLs guide](https://iroha1203.dev/archsig/skills/)).
2. **Walk through a hands-on cycle (5-minute Quick Start)**:
   The [5-Minute Quick Start](https://iroha1203.dev/archsig/quickstart/) walks through a 3-layer Kubernetes YAML, TypeScript, and Terraform setup covering cross-layer checks, simultaneous repair, QA test generation, and an impossibility proof. Right after unpacking, verify the binary with:

```sh
./bin/archsig version
./bin/archsig help
```

---

## 5. Closing

2026 was the year the mathematical foundation was rebuilt from scratch and shipped as a single Rust binary. With v0.6.1, that engine is now tuned to run smoothly inside everyday parallel AI development, CI, QA, and security auditing.

In 2027, both the theory and the CLI will keep moving forward together. Grab the v0.6.1 archive and let me know what invariants or workflows you want to put through the engine next.

Wishing you a great 2027!

- **Canonical Article**: https://iroha1203.dev/outreach/blog/archsig-v0-6-1/
- **ArchSig v0.6.1 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.1
- **GitHub Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig Documentation**: https://iroha1203.dev/archsig/
