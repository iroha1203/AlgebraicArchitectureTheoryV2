<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 7: UC 3 — Test Design & Optimization)
- Target audience: Engineers and QA/platform teams dealing with slow CI from large AI-generated test suites. Stands on its own without reading Days 5–6.
- Takeaways:
  1. Why naively merging tests causes fault collisions—and how base-3 reward weights (`1, 3, 9, 27...`) let one batch execution uniquely diagnose every item's missing/double-grant fault.
  2. Three ArchSig techniques for PR test optimization: Selection (`diff --impact`), Reduction (`plan-obs --check-fibers`), and Synthesis (`solve` verifying unique minimal repair).
  3. Understanding the fault-model assumptions and what to measure before adopting test synthesis in real CI pipelines.
-->

# [UC 3: Test Optimization] AI-Generated Tests Made CI Slow — How Far Can You Merge Tests Without Missing Bugs?

*Using base-3 input design, fiber checks, and repair verification to merge redundant game-reward tests safely without losing bug diagnosis.*

> **ArchSig Advent Calendar 2026 — Day 7 (Practical Use Case 3: Test Design & Optimization)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–6.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Compressing a mountain of heavy RPG chest tests into one base-3 batch claim](../assets/archsig_advent_day07_cover.png)

AI coding agents write tests at breathtaking speed. That sounds great until a PR lands with dozens of repetitive test cases and CI turns sluggish.

In review, you want to ask: "Can we merge these into one faster test?"—but one question stops you:

**"If we merge these tests, which bugs will become indistinguishable?"**

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 3: Test Optimization (Day 7).** Staying with our RPG Reward Post (QuestVault), we use ArchSig to merge tests without losing bug detection or repair accuracy.

---

## 1. Start with a Game's "Claim All" Button

Suppose you are testing **batch claiming** two rewards, A and B, into a player's wallet. Consider two nasty bugs:

- **Bug 1 (Missing A)**: Reward A is dropped (`0×`), Reward B is normal (`1×`).
- **Bug 2 (Duplicated A, Missing B)**: Reward A is double-granted (`2×`), Reward B is dropped (`0×`).

If your test master data sets **`A = 1 G, B = 2 G`**, what wallet delta do you observe?

| Implementation | A count | B count | Delta (`A=1, B=2`) | Delta (`A=1, B=3`) |
| --- | ---: | ---: | ---: | ---: |
| Healthy | 1 | 1 | `+3 G` | `+4 G` |
| **Bug 1 (A missing, B ok)** | 0 | 1 | **`+2 G`** | **`+3 G`** |
| **Bug 2 (A double, B missing)** | 2 | 0 | **`+2 G`** | **`+2 G`** |

With `A=1, B=2`, both bugs produce **`+2 G`**. The test fails, but you cannot tell whether A disappeared or A duplicated while B disappeared.

Simply changing **B from `2` to `3`** separates them cleanly into `+3` and `+2`.

In general, if each reward can independently fire `0` (missing), `1` (ok), or `2` (double) times, assigning base-3 weights **`1, 3, 9, 27, ...`** lets you recover every single reward's grant count from **one single batch claim**. Even with **16 daily, weekly, and achievement reward slots**, one merged "Claim All" test using base-3 weights (`1, 3, 9, 27, ..., 14,348,907 G`) distinguishes every missing or double-granted slot at once—without running 16 separate test setups:

| Reward Slot | Slot 1 | Slot 2 | Slot 3 | Slot 4 | … | Slot 16 |
| --- | ---: | ---: | ---: | ---: | :---: | ---: |
| Test gold weight | `1` | `3` | `9` | `27` | … | `14,348,907` |

---

## 2. Three Ways ArchSig Verifies Test Optimization

In a PR review, ArchSig supports test optimization in three steps:

1. **Selection (`diff --impact`)**: Find only the Laws affected by the changed master data or code so you know which tests actually matter for this diff.
   ```sh
   archsig diff --impact --changed data/season1_rewards.json -H
   ```
2. **Reduction (`plan-obs --check-fibers`)**: Before deleting a test, check whether two implementations—one valid, one broken—produce the exact same remaining observations (`delta`). If ArchSig finds a counterexample pair, reject the reduction.
   ```sh
   archsig plan-obs --check-fibers \
     --expose BatchClaimRules.wallet_only \
     --target BatchClaimRules.exact_once --snapshot v_batch_bad -H
   ```
3. **Synthesis (`solve` — today's star)**: Verify that your merged input (`wa=1, wb=3`) not only detects violations, but uniquely determines the **exact same minimal repair** via `solve`.

Testing Bug 2 (`ka=2, kb=0`, observed `delta=2` under `wa=1, wb=3`):

```sh
archsig solve --change BatchClaimRules.fix_grants \
  --target BatchClaimRules.exact_once --snapshot v_batch_base3 -H
```

```text
[ESTABLISHED] solve (h_sol_134ae0eccef8) — exit 0
Summary: BatchClaimRules.fix_grants: Z SNF solver found exact integer repair (kernel_dim=0)

Candidates (1):
  #0: [repair] dka=-1, dkb=1 (cost=2)
     changes: b1.ka=1, b1.kb=1
```

There are two steps here. Reading the wallet delta `2` in base 3 gives two grants of A and zero of B. With `ka=2, kb=0` recorded in the model, `solve` finds exactly one way to bring both counts back to one, `dka=-1, dkb=1`. **`kernel_dim=0` tells us that this repair is unique.**

---

## 3. Bonus Capability: Checking Arbitrary Operation Sequences (`verify --all-words`)

Even after optimizing unit tests, one nagging fear remains: **"What if a player repeats upgrade or claim operations 10 or 100 times in any order?"**

`archsig verify --all-words` checks unguarded or finite-guarded (`Bool` / enum) operations across arbitrary sequence lengths—returning the shortest failing sequence and safe region when a bug exists (and handing numeric-guarded concurrency off to TLA+ on Day 11).

---

## 4. Assumptions and Limits Before Adopting in CI

Keep the boundaries of this technique clear:

- **Fault-model scope**: Base-3 weights (`1, 3, 9, 27...`) assume each reward fires independently `0`, `1`, or `2` times. Triple-grant bugs (`3 × 1 G == 1 × 3 G`), amount-dependent branches (e.g., special handling above `100 G`), or crediting the wrong player fall outside this model.
- **Measure end-to-end CI impact**: Merging tests cuts test execution count, but if build or fixture startup dominates your pipeline, wall-clock savings may be smaller. Always check both unmodeled fault classes and total CI job duration.

---

## Summary and What's Next

In **Stage 3 (Test Optimization)**, we combined selection (`diff --impact`), fiber-checked reduction (`plan-obs --check-fibers`), and base-3 input synthesis (`solve`)—staying right inside our RPG Reward Post domain.

Tomorrow on **Day 8 — "[UC 4: Spec Change & Refactor] Keep the Design or Redesign from Scratch?"**, Season 2's spec changes arrive—and we close the 4-day development cycle by computing whether a change can stay inside an internal refactor or must loop back to Day 5's design phase.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
