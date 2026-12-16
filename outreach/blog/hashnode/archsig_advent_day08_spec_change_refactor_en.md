<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 8: UC 4 — Spec Change & Refactoring)
- Target audience: Engineers and tech leads deciding whether a specification change or internal refactor can preserve the current architecture or requires going back to design. Stands on its own without reading Days 5–7.
- Takeaways:
  1. Keeping source code as SSOT: safely tracking line shifts (`lock --relocate`) and isolating impacted Laws (`diff --impact`).
  2. Branch A (Keep the design): verifying that an internal storage refactor preserves public API behavior (`compose --internal-replace`).
  3. Branch B (Redesign from scratch): catching an integer-constraint impossibility (`solve --diagnose`) before writing code, looping cleanly back to Day 5's design phase.
-->

# [UC 4: Spec Change & Refactor] Keep the Current Design, or Go Back to Design?

*How ArchSig tracks code freshness, proves internal refactors preserve public APIs, and catches impossible integer spec changes before you waste a sprint.*

> **ArchSig Advent Calendar 2026 — Day 8 (Practical Use Case 4: Spec Change & Refactor)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–7.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Split-path crossroads: internal chest refactoring vs. looping back to design](../assets/archsig_advent_day08_cover.png)

The hardest call in software engineering arrives with a major spec change or refactor:

- **"Can we keep the current design and handle this with an internal rewrite + tests?"**
- **"Or does the new requirement break the current architecture so we must loop back to design?"**

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 4: Spec Change & Refactor (Day 8).** Season 2 arrives for our RPG Reward Post (QuestVault), and we use ArchSig to decide between the two return arrows in the diagram.

---

## 1. Keeping Models Fresh When Code Moves

Before checking big changes, routine edits shift line numbers. Because ArchSig treats **source code as the Single Source of Truth (SSOT)**, `archsig-diff-check` handles drift in three clean steps:

1. `archsig status --freshness` separates pure line shifts (`line_shifted`) from actual content edits (`stale_content`).
2. `archsig lock --relocate` safely updates line ranges for unchanged lines without silently overwriting edited code (edited anchors require explicit review and `--rehash --anchor`).
3. `archsig diff --impact --changed data/season1_rewards.json` lists only the Law declarations affected by the diff.

Adding two comment lines at the top of `src/reward_post.ts` shows how cleanly drift recovery works:

```text
$ archsig status --freshness -H
[REFUTED] status — exit 1
Findings (2):
  1. [violation / blocking] anchor `src/reward_post.ts:4-7` shifted to 6-9 (line_shifted)

$ archsig lock --relocate -H
[ESTABLISHED] lock — exit 0
Summary: relocated 1 anchor(s), skipped 0
```

---

## 2. Branch A (Keep the Design): Proving an Internal Refactor Safe

First, the team wants to refactor the Reward Post's internal storage from a flat counter (`legacy_counter`) to 2-unit bundle slots (`bundle_slots`), while keeping the public client API (`claimed_gold` and `remaining_quota`) completely unchanged.

We test a broken conversion first (`SlotPostLayoutBroken`, where the cap accidentally became `1200`):

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutBroken \
  --snapshot v_design -H
```

```text
[REFUTED] compose (h_cmp_acf9c4890be8) — exit 1
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutBroken`: refuted
```

Now we test the corrected layout (`SlotPostLayoutValid`, preserving total quota `1000`):

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutValid \
  --snapshot v_design -H
```

```text
[ESTABLISHED] compose (h_cmp_20d5915609e1) — exit 0
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyPostLayout` and `SlotPostLayoutValid`
```

The public API relations match identically. You can also run `archsig verify --closed-scope` to confirm future fixes stay strictly inside local internals without touching public APIs. We take the **green return arrow**: keep the design, rewrite the internals, and move to testing (Day 7).

---

## 3. Branch B (Redesign): Catching an Integer Impossibility

Second, product adds a Season 2 rule: a 2-player party must split a `101 G` reward pool into **exact equal integer shares (`Z`)** with no rounding (`2 * s.share == 101`).

Running `archsig solve --diagnose --rational-relax`:

```sh
archsig solve --change PartySplitRules.adjust_share \
  --target PartySplitRules.odd_even_split \
  --snapshot v_design --diagnose --rational-relax -H
```

```text
[REFUTED] solve (h_sol_f71151147c4c) — exit 1
Summary: PartySplitRules.adjust_share: no integer repair exists under Z SNF exact arithmetic

Findings (3):
  1. [realization / info] ... ds=1/2 (rational_relaxation_comparison)
  3. [obstruction / blocking] ... mod 2^2 = 4 ... (integer_prime_power_unsolvable)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

ArchSig cleanly separates the rational reference (adding `ds = 1/2` to the original `50 G` gives `50.5 G` per player) from the exact integer verdict (`integer_prime_power_unsolvable` at `mod 2^2 = 4`). We take the **orange return arrow**: loop back to **Day 5 (Design)** to either make the pool even or define a remainder rule before touching code.

---

## 4. Closing the Core 4-Day Cycle — And What Comes Next

Over Days 5–8, **one unified Law** carried us through the entire cycle:

- **Day 5 (Design)**: Explore designs and future-change resilience before coding.
- **Day 6 (Implement & Repair)**: Catch violations, triage reading conflicts, and compute minimal repairs.
- **Day 7 (Test Optimization)**: Merge heavy tests safely without losing bug diagnosis.
- **Day 8 (Spec Change & Refactor)**: Decide mathematically whether to refactor internally or loop back to design.

Starting tomorrow, **Days 9–11** push this workflow into harder territory: multi-team parallel PRs, undocumented legacy code, and concurrent state machines.

Tomorrow on **Day 9 — "[UC 5: Teams & Multi-Language] Preventing 'Green Alone, Broken Together' Merges"**, we catch cross-service PR collisions across Go, TypeScript, and Rust before anyone hits Merge.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
