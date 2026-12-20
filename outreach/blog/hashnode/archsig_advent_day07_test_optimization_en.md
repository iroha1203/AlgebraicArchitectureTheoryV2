<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 7: UC 3 — Test Design & Optimization)
- Target audience: Engineers and QA/platform teams dealing with slow CI from large AI-generated test suites. Stands on its own without reading Days 5–6.
- Takeaways:
  1. Why naively merging tests causes fault collisions—and how base-3 reward weights (`1, 3, 9, 27...`) let one batch execution uniquely diagnose every item's missing/double-grant fault (including real-world OSS speedup context).
  2. Three ArchSig techniques for PR test optimization: Selection (`diff --impact`), Reduction (`plan-obs --check-fibers` counterexample pairs), and Synthesis (`solve` verifying unique minimal repair).
  3. "What else it can do": order-sensitive test inputs that separate execution-order bugs (retry race vs. double loop) from a single integer output without logging or instrumentation.
-->

# [UC 3: Test Optimization] AI-Generated Tests Made CI Slow — How Far Can You Merge Tests Without Missing Bugs?

*Using base-3 input design, fiber checks, and repair verification to merge redundant game-reward tests safely—and even separate retry races from double loops in one integer.*

> **ArchSig Advent Calendar 2026 — Day 7 (Practical Use Case 3: Test Design & Optimization)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–6.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Compressing a mountain of heavy RPG chest tests into one base-3 batch claim](../assets/archsig_advent_day07_cover.png)

AI coding agents write tests at breathtaking speed. That sounds great until a PR lands with dozens of repetitive test cases and CI turns sluggish.

In review, you want to ask: "Can we merge these into one faster test?"—but one question stops you:

**"If we merge these tests, which bugs will become indistinguishable?"**

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

> **Storyline Position (Stage 3: Season 1 Live Ops & Growing PRs)**
> Continuing with our online RPG's Reward & Economy backend (QuestVault), we calculate exactly how far tests can be merged without blinding CI.

---

## 1. Merging a "Claim All" Batch Test

Consider testing the Reward Post's **"Claim All"** action with Reward A and Reward B. You might ask: "Why not just return an array `[slotA, slotB]`?" In real production systems—DB balance diffs, public APIs, payment ledgers, or blockchain state—**only a single aggregate balance is observable from the outside** without adding invasive instrumentation.

Imagine two bugs under that constraint:

- **Bug 1 (Missing)**: Reward A is dropped (0x), Reward B is normal (1x)
- **Bug 2 (Duplicated + Missing)**: Reward A is granted twice (2x), Reward B is dropped (0x)

Compare the wallet delta under naive weights (`A = 1, B = 2`) versus base-3 weights (`A = 1, B = 3`):

| Implementation State | A count | B count | Delta (`A=1, B=2`) | Delta (`A=1, B=3`) |
| --- | ---: | ---: | ---: | ---: |
| Normal | 1 | 1 | `+3 G` | `+4 G` |
| **Bug 1 (A missing)** | 0 | 1 | **`+2 G`** | **`+3 G`** |
| **Bug 2 (A twice, B missing)** | 2 | 0 | **`+2 G`** | **`+2 G`** |

Under `A = 1, B = 2`, both bugs produce `+2 G` and collide. Worse, in live RPGs equal-value grants like a `100 G` maintenance apology and a `100 G` daily reward sit side by side—so a normal `(1, 1)` run and a buggy `(2, 0)` run both produce `+200 G`, letting a bug slip past green CI.

Switching to **base-3 weights (`1, 3, 9, 27, ...`)** turns each ternary digit of the final wallet delta into an exact indicator (`0`, `1`, or `2` grants) for every slot. Even with **16 reward slots**, a single "Claim All" execution with weights `1, 3, 9, ..., 14,348,907` separates all missing/duplicate faults simultaneously. In real-world OSS validation (Go Ethereum / Geth balance-crediting tests), this exact base-3 aggregation design achieved a **7.56x initial test-suite speedup**.

---

## 2. The Three ArchSig Steps: Select, Prune, Synthesize

### Step 1 — Select: Narrow to Impacted Laws (`diff --impact`)

When `data/season1_rewards.json` changes in a PR, isolate only the affected declarations before running heavy test suites:

```sh
archsig diff --impact --changed data/season1_rewards.json -H
```

### Step 2 — Prune: Reject Unsafe Test Reductions with Counterexample Pairs (`plan-obs --check-fibers`)

Before dropping individual assertions and keeping only the aggregate `delta` (`BatchClaimRules.wallet_only`), check whether passing and failing runs collapse to the same observation:

```sh
archsig plan-obs --check-fibers \
  --expose BatchClaimRules.wallet_only \
  --target BatchClaimRules.exact_once --snapshot v_batch_collision -H
```

```text
[REFUTED] plan-obs (h_obs_9f5cb6346122) — exit 1
Summary: plan-obs --check-fibers (BatchClaimRules.exact_once): 1 visibility gap counterexample(s)

Findings (1):
  1. [visibility_gap / blocking] subjects `ok_run` (pass) and `dup_run` (fail)
     on `BatchClaimRules.exact_once` agree on exposed observers (fiber_separation_counterexample)
     at src/batch_claim.ts:2-4 [observed / static_analysis]

Next Actions (1):
  - [ask_human: adopt_required_law] options=[expose_missing_field, strengthen_expose]
    exposed interface does not separate satisfying vs violating subjects
```

ArchSig blocks unsafe test pruning by returning an explicit counterexample pair (`ok_run` vs. `dup_run`). In practice, the AI agent handles the check for you:

```text
Human: "Our batch-claim tests are slow. Can we merge them into one wallet-delta check?"
AI (archsig-spec-check): runs `plan-obs --check-fibers`
ArchSig: `[REFUTED]` (`ok_run` and `dup_run` collide on `delta=2`)
AI: "Equal reward amounts hide a double-grant + drop bug. Want me to switch test inputs to base-3 weights (1, 3, 9...) first?"
```

### Step 3 — Synthesize: Verify Unique Minimal Repair (`solve`)

With base-3 weights (`wa = 1, wb = 3`), observing `delta = 2` uniquely decodes `ka = 2, kb = 0`. Running `archsig solve` confirms that the minimal repair is also unique (`kernel_dim=0`):

```sh
archsig solve --change BatchClaimRules.fix_grants \
  --target BatchClaimRules.exact_once --snapshot v_batch_base3 -H
```

```text
[ESTABLISHED] solve (h_sol_0b0268de7738) — exit 0
Summary: BatchClaimRules.fix_grants: Z SNF solver found exact integer repair (kernel_dim=0)

Candidates (1):
  #0: [repair] dka=-1, dkb=1 (cost=2)
     changes: b1.ka=1, b1.kb=1
```

---

## 3. What Else It Can Do: Separating Retry Races from Double Loops in One Integer

Plain addition (`1, 3, 9...`) has one blind spot: **execution order**.

In a 3-stage reward pipeline, a network retry race (`stage1 -> stage2 -> stage1`) and a local double-loop bug (`stage1 -> stage1 -> stage2`) both execute stage 1 twice and stage 2 once, collapsing to the same sum.

By upgrading each stage's test transform from plain addition to a **multiply-and-add rule $f_i(x) = n x + b_i$** (where $n$ is the number of stages, starting from $x_0 = 1$, $b = (0, 1, 2)$, total input budget just `4`), the final integer becomes a base-$n$ trace encoding so different execution orders never collide:

- For 3 stages ($n = 3$, $f_0(x)=3x+0$, $f_1(x)=3x+1$, $f_2(x)=3x+2$, starting at $x_0 = 1$), the two bugs land on distinct integers so `archsig solve` pinpoints the exact fix (`retry_race` vs. `local_loop`) with zero instrumentation:

| Execution Pattern | Step-by-Step Calculation (start `1`) | Final Output |
| --- | --- | ---: |
| **Retry race (`1 -> 2 -> 1`)** | `1` -> `4` -> `14` -> `3*14 + 1` | **`43`** |
| **Double loop (`1 -> 1 -> 2`)** | `1` -> `4` -> `13` -> `3*13 + 2` | **`41`** |

- Across 16 stages, the required input budget collapses from exponential `21,523,360` to quadratic `121` (a **177,879x compression**).

---

## 4. Assumptions and Practical Limits

- **Fault model boundaries**: Base-3 weights assume each slot executes `0`, `1`, or `2` times independently. Triple grants (`1 * 3 == 3 * 1`), value-dependent threshold branches (e.g., special handling above `100 G`), or wrong-recipient bugs require additional checks.
- **Measure end-to-end CI time**: If build or database startup dominates your CI pipeline, compressing test cases reduces test runtime without shrinking fixed overhead. Track both missed faults and total job duration.

---

## Wrap-Up & Next Up

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-diff-check` + `archsig-spec-check`
- **Prompt**: "Narrow the impacted Laws for this PR and check whether merging these tests preserves bug separation."
- **What to look at**: Counterexample pairs from `plan-obs --check-fibers` and `kernel_dim=0` from `solve`.

Today we covered **Stage 3 (Test Design & Optimization)**: selecting impacted Laws (`diff --impact`), blocking blind test pruning (`plan-obs --check-fibers`), and synthesizing inputs (`solve`) that preserve exact bug diagnosis.

Tomorrow on **Day 8 — "[UC 4: Spec Change & Refactor] Keep the Current Design, or Go Back to Design?"**, Season 2's major update arrives—and we use ArchSig to decide mathematically whether an internal storage rewrite is safe or an integer raid-split constraint forces a return to Day 5's design phase.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
