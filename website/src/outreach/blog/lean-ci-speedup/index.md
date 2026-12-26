---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Taming a 40-Minute Lean CI: Three Rounds, Three Wrong Suspects",
  "title": "Taming a 40-Minute Lean CI: Three Rounds, Three Wrong Suspects | iroha1203.dev",
  "description": "How measurement-driven profiling cut Lean 4 CI from 41 minutes to 12 minutes—exposing repeated graph walks, bad cache timing, and costly definitional unfolding.",
  "dateStr": "2026-08-02",
  "tags": [
    "Lean 4",
    "CI",
    "Performance"
  ],
  "cover": "/assets/outreach/hashnode_lean_ci_speedup_cover.jpg",
  "ogImage": "/assets/outreach/hashnode_lean_ci_speedup_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 150,
  "hashnodeUrl": "https://blog.iroha1203.dev/taming-a-40-minute-lean-ci"
}
---

## Summary

- In our Lean 4 + mathlib project, GitHub Actions CI used to take 41 minutes on every PR. After three rounds of measurement-driven optimization, a worst-case full rebuild of the heaviest files takes 12 minutes, and an ordinary PR finishes in a few minutes on an incremental build.
- In all three rounds, the initial hypothesis (splitting a large file, checking cache keys, splitting a heavy module) was rejected by profiling. The actual causes were repeated graph traversal, a cache save running before the build, and definitional unfolding costs during type checking.
- Nearly all measurement and implementation was carried out by AI agents, while the human approved numeric targets, measurement rules, and CI acceptance. The second half of this article documents the guardrails that kept the autonomous loop from settling for weak workarounds.

| Target | Before | After |
| --- | --- | --- |
| Kernel axiom audit | 7m 11s | **11s** |
| Ordinary PR build | 41m (full rebuild, always) | **a few minutes (incremental)** |
| Worst case (heaviest files fully rebuilt) | 41m (same) | **12m** |

Each round below follows the same sequence: **problem → hypothesis → verification → fix**. Lean-specific terms are introduced as needed.

## 1. Background and Lean terminology

The codebase is [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2), a monorepo formalizing a theory of software architecture in Lean 4.

Five Lean concepts appear in this article:

| Term | Role |
| --- | --- |
| **Lean 4** | A proof assistant in which mathematical proofs are machine-checked by a small trusted kernel |
| **mathlib** | Lean's community mathematics library (over 1.5 million lines at the time of writing), which provides standard mathematical foundations at a corresponding build scale |
| **lake** | Lean's build tool (analogous to `cargo` or `npm`), building per module and emitting `.olean` artifacts |
| **elaboration** | Lean's compilation phase (type inference, implicit-argument resolution, and proof checking), accounting for most build time |
| **declaration** | An individual definition or theorem |

The project audits over 4,000 declarations. One heavyweight file—constructing algebraic-geometry schemes on top of mathlib—took 38 minutes to build on its own.

CI runs on GitHub Actions. Alongside `lake build`, every PR runs a **kernel axiom audit** verifying that every theorem is genuinely proved with no unproved placeholders. That gate is mandatory.

## 2. Round 1: Kernel axiom audit, 7m 11s → 11s

### Problem

Lean checks every theorem against its axioms, but it provides `sorry` as a placeholder that emits a warning and silently introduces an internal `sorryAx` axiom. Users can also introduce arbitrary unproven propositions via `axiom`.

A green build alone therefore cannot distinguish complete proofs from proofs with hidden axioms. The axiom audit walks each declaration's dependency graph to collect all reachable axioms and verifies that only Lean/mathlib's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`) appear.

Lean exposes this traversal as `collectAxioms` (the same mechanism behind `#print axioms`). Our CI called it on every declaration—1,207 at the time, over 4,300 today—spending 7 minutes 11 seconds on the audit step alone.

### Hypothesis

The audit entry point was a 5,000+ line file listing every audited declaration. The initial assumption was that elaborating this large file was slow and splitting it would speed up the step.

### Verification

Measuring the breakdown before editing refuted the hypothesis:

- Import resolution: ~10 seconds
- Elaborating the 5,000-line declaration list: **zero measurable difference** (varying the line count did not change audit time)
- `collectAxioms` × 1,207 declarations: **~5 minutes**

The bottleneck was not file size but how `collectAxioms` was called. It walks the dependency graph from scratch for each declaration. Because all project declarations share the same large mathlib foundation, 1,207 declarations were traversing roughly the same graph 1,207 times—an $O(\text{declarations} \times \text{graph})$ cost. Splitting the file changes neither factor.

### Fix

We split the audit into two phases:

1. **Success path**: share a single visited set across all declarations and traverse the dependency graph once ($O(\text{graph})$). Since the gate checks whether the union of reachable axioms stays within the standard three, a shared traversal yields the same verdict as per-declaration walks.
2. **Failure path**: only if a non-standard axiom is found, fall back to the per-declaration traversal to report exactly which declaration introduced it in the original error format.

In CI, the audit dropped from 7m 11s to 11s, and the `lake build` job at the time dropped from about 9.5 minutes to 2m 12s.

**Round 1 takeaway**: check "work per call × call count" before blaming file size, and record rejected hypotheses (such as file splitting) so the same path is not retried later.

## 3. Round 2: 41 minutes on every PR — cache saved before the build

### Problem

After Round 1 in mid-July, the `lake build` job ran in just over two minutes. Over the next two weeks, several heavyweight algebraic-geometry files landed, and every PR—even one editing a single file—began running a ~41-minute cold build.

Lean supports incremental builds via `.olean` files under `.lake/build`. A cache was configured in CI, yet incremental builds were not happening.

### Hypothesis

A cache key mismatch (such as a toolchain hash drift) or cache eviction due to quota limits.

### Verification

Reading the CI log timestamps before inspecting keys revealed two lines one second apart:

```text
23:19:35  Cache save   (final internal step of lean-action)
23:19:36  lake build +Formal.AG starts
```

The cache was being saved **before** the project build started.

We configured [lean-action](https://github.com/leanprover/lean-action) (a composite action) with `build: false` and ran `lake build` in a subsequent workflow step. Because a composite action's internal steps complete before any following workflow step, `lean-action`'s internal cache-save step archived `.lake` before our code was compiled. The 2.15 GiB archive contained only mathlib artifacts; the project's own `.olean` files were never cached.

In addition, prebuilt mathlib artifacts are already distributed on Azure and fetched via `lake exe cache get` (about 15 seconds in our measurements, environment-dependent). Storing 2.15 GiB of mathlib in GitHub cache across four generations consumed most of the 10 GiB repository cache quota without helping incremental builds.

Note that `lean-action`'s built-in cache works as intended in its standard mode where the action runs the build itself; the mismatch came from combining `build: false` with an external build step.

### Fix

We separated cache responsibilities:

- Disable `lean-action`'s GitHub cache (`use-github-cache: false`) and continue fetching mathlib from Azure.
- Explicitly restore `.lake/build` before the build and save it immediately after the build.
- Prefix the key with hashes of `lean-toolchain` and `lake-manifest.json` so toolchain or mathlib updates trigger a clean cold build.
- Run save with `if: always()` so failed builds still persist partial `.olean` artifacts for faster follow-up runs.

The workflow excerpt:

```yaml
- name: Restore Formal build cache
  uses: actions/cache/restore@v5
  with:
    path: .lake/build
    key: formal-build-${% raw %}{{ runner.os }}{% endraw %}-${% raw %}{{ hashFiles('lean-toolchain', 'lake-manifest.json') }}{% endraw %}-${% raw %}{{ github.sha }}{% endraw %}
    restore-keys: |
      formal-build-${% raw %}{{ runner.os }}{% endraw %}-${% raw %}{{ hashFiles('lean-toolchain', 'lake-manifest.json') }}{% endraw %}-

- name: Build
  run: lake build +Formal.AG

- name: Save Formal build cache
  if: always()
  uses: actions/cache/save@v5
  with:
    path: .lake/build
    key: formal-build-${% raw %}{{ runner.os }}{% endraw %}-${% raw %}{{ hashFiles('lean-toolchain', 'lake-manifest.json') }}{% endraw %}-${% raw %}{{ github.sha }}{% endraw %}
```

PRs not touching the heavyweight geometry files dropped to a few minutes via cache hit and incremental build.

**Round 2 takeaway**: when a cache appears ineffective, check step ordering and timestamps before debugging keys—especially when using composite actions.

## 4. Round 3: The 38-minute `Geometry.lean` — splitting did not reduce total work

### Problem

The remaining bottleneck was a single file, `Geometry.lean` (5,129 lines, 108 declarations), which constructs schemes on top of mathlib. It took 38.3 minutes in CI—46% of total project CPU time. Even with Round 2's cache, any PR touching its upstream paid the full 38 minutes.

Before starting, we fixed the acceptance bar and measurement method: **longest module $\le 600$ seconds, total across target modules $\le 1{,}800$ seconds**, judged by module times from a single GitHub Actions full build.

### Hypothesis

Splitting the file into multiple modules along its dependency graph would reduce rebuild scope and enable parallel compilation.

### Verification

We profiled per-declaration timings using Lean's built-in profiler:

```bash
lake env lean --profile --json \
  -Dprofiler.threshold=10 \
  -Dtrace.profiler=true -Dtrace.profiler.threshold=10 \
  -Dtrace.profiler.output=geometry-before-trace.json \
  Formal/AG/Examples/StandardGeometryReference/Geometry.lean
```

Kernel type checking accounted for 57% of runtime and `defeq` (definitional equality checking) for 39%, concentrated in roughly a dozen declarations. We split the file into a 7-module DAG:

```text
RawGeometry
└─ SectionRings
   ├─ LeftRestriction
   ├─ RightRestriction
   ├─ OverlapLeftRestriction
   └─ OverlapRightRestriction   * these four import nothing from each other -> build in parallel
      └─ Scheme
```

To verify that the refactor preserved every theorem statement, we captured `#check` output for all 168 public declarations (794 lines) before and after the split under the same toolchain and printing options and confirmed matching SHA-256 hashes.

Measured in CI, however, the split **missed both targets**: longest module 770 seconds (target 600), total 2,483 seconds (target 1,800). Splitting improves parallelism and shrinks rebuild scope, but it does not reduce total elaboration work; module-boundary overhead slightly increased the sum.

A closer look at the trace showed that the cost came from **definitional unfolding** around specific definitions. During unification and type checking, Lean unfolds definitions to compare terms. Here, large-bodied definitions computing scheme components were being unfolded while checking lemmas about them, causing term sizes to grow and producing 15–104 second operations inside individual commands.

We also tested two standard mathlib idioms (`CommRingCat.hom_ext` and `congrArg CommRingCat.ofHom`). Neither improved the measured times, so both were discarded.

### Fix

We restructured the hot declarations so the type checker no longer needed to unfold large bodies:

- Separate value definitions from proofs about those values.
- State lemmas in terms of named functions rather than unfolded expressions so unification matches on names.
- Consolidate a proof pattern duplicated across four theorems into a shared lemma to avoid paying the same check four times.

In a focused single-file build, the heaviest module (`RawGeometry`) dropped from **291 seconds to 11 seconds**, and the operations that previously took 15–104 seconds peaked at 57.5 milliseconds.

In the final CI full build on the merge commit, the 7 modules totaled **1,750 seconds (29.2 min) $\le 1{,}800$ s**, with the longest module at **468 seconds $\le 600$ s**.

The merge commit's CI run combines all three rounds:

| Step | Time |
| --- | --- |
| Restore Formal build cache | 3s (cache hit — Round 2) |
| Build (incl. full rebuild of all 7 modules) | 9m 29s (parallel DAG + lighter modules — Round 3) |
| Kernel axiom audit | 26s (shared traversal — Round 1) |
| **Whole job** | **11m 57s** |

**Round 3 takeaway**: module splitting buys parallelism and smaller incremental rebuilds, not lower total work. Reducing total work requires targeting the specific bottleneck identified by profiling, and the two should be measured and judged separately.

## 5. AI-driven optimization and operational guardrails

Nearly all measurement and implementation across the three rounds was performed by AI agents: Rounds 1 and 2 in interactive sessions, and Round 3 in an autonomous loop driven by a requirements document (PRD). During implementation, the human had two responsibilities (with upstream PRD authoring also done collaboratively, where the human chose direction and reviewed):

1. **Approve the numeric targets and measurement method up front.**
2. **Accept or reject based on measured CI values.**

### The PRD Loop

The autonomous workflow used in Round 3—the **PRD Loop**—is codified as an agent instruction document (SKILL):

- Input is a single PRD stating the problem and numeric acceptance criteria, launched with `$prd-loop <path-to-PRD>`.
- Each iteration follows a small unit: gap analysis → issue → implementation PR → adversarial review → merge → ledger sync (one iteration = one issue = one PR).
- A separate AI review gate judges every PR. After two rounds of "needs changes," the third escalates to a stricter specialized gate (a dedicated math/Lean review gate); if that still fails, the item is marked `stalled` for human review.
- Progress is stored in GitHub issues rather than session memory so interrupted runs resume cleanly.
- Once all conditions appear satisfied, an independent completion audit re-reads the PRD from scratch and verifies every criterion against code, tests, and CI logs.

Round 3 completed in under a day across three PRs (split, reduction, closeout), with human intervention limited to a handful of GitHub comments. Completed PRDs are deleted from the repository after closeout so they do not drift from reality; permanent records remain in issues, PRs, and CI logs.

### Guardrails against cheap workarounds

Left unconstrained, autonomous loops tend to converge on the lowest-effort path to a merge—editing docs instead of code, weakening criteria by reinterpretation, or quietly deferring hard items. After observing these patterns in earlier runs, we added five explicit rules:

- **No docs-only check-offs**: criteria requiring code or verification cannot be closed by documentation or ledger edits alone.
- **No reinterpretation or downgrading**: unmet criteria must be escalated as `blocked`, not softened. Stopping is documented as normal loop behavior, not failure.
- **Invariant PRD**: the agent cannot edit its own acceptance bar; defects in the PRD are reported by stopping.
- **Checklists are not evidence**: prior checkmarks carry no authority; the completion audit independently re-extracts criteria and checks primary artifacts (code, tests, CI logs).
- **No self-grading**: the completion auditor receives only the PRD path and issue numbers, never the implementer's claim of completion. If a review gate cannot run, the loop fails closed.

The underlying design principle is straightforward: **make stopping honestly cheaper than pushing through with a weak claim.**

### Where the structure paid off: the miss report

After the split PR in Round 3, the agent reported on its own: "Longest 770 seconds, total 2,483. Targets missed; this PR does not claim completion. Profile-driven reduction continues in the next PR." Without human prompting, it opened the reduction issue on the next iteration and merged the passing PR the same day.

When the passing bar and measurement method are fixed before coding, reinterpretation is disallowed, and an independent audit checks measured values, a discrepancy between claim and measurement forces the claim—not the bar—to yield.

## 6. Conclusion

- **Axiom audit (7m 11s → 11s)**: caused by unshared per-declaration graph walks, not file size.
- **41-minute PR builds (→ incremental builds in minutes)**: caused by a cache save running before the build, not cache keys.
- **38-minute file (→ 29m total, 8m longest, 12m worst-case run)**: caused by definitional unfolding cost, not line count.

All three initial hypotheses were wrong, and recording each rejected path (file splitting in Round 1, two standard idioms in Round 3) prevented repeating dead ends. For AI-assisted optimization, the practical rule is simple: let the agent measure, and fix the acceptance bar and measurement method before handing over the code.

## References

- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
- Composite action referenced: [leanprover/lean-action](https://github.com/leanprover/lean-action)
