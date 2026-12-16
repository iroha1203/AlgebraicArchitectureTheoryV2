<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 6: UC 2 — Implement, Verify, Repair)
- Target audience: Engineers delegating implementation to AI coding agents who want deterministic spec verification and minimal repair loops. Stands on its own without reading Day 5.
- Takeaways:
  1. Reusing the exact Law written at design time to verify real implementation code with 1-based line anchors (`record` -> `verify`).
  2. Keeping `static_analysis` facts strictly separate from `llm_candidate` readings and prioritizing conflicts for human review (`triage`).
  3. Closing the loop from violation detection to minimal repair (`solve`) and re-verification.
-->

# [UC 2: Implement & Repair] Observing Real Code Against One Law and Fixing Violations

*How to reuse your design Law without rewriting it—catching implementation bugs, triaging LLM reading conflicts, and computing minimal repairs.*

> **ArchSig Advent Calendar 2026 — Day 6 (Practical Use Case 2: Implement, Verify & Repair)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Day 5.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Repairing an overflowing RPG reward chest by inspecting master data and code](../assets/archsig_advent_day06_cover.png)

AI coding agents produce implementation code in seconds. Yet subtle slips—constants that exceed a daily cap, or an agent misreading a branch condition—still sneak into pull requests.

Yesterday on Day 5, we captured the rules for our online RPG's Reward Post (QuestVault) in a single **Law (`RewardRules`)**. Today, **without changing a single line of that Law**, we verify the AI's code, resolve a reading conflict, and compute a minimal repair.

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 2: Implement & Repair (Day 6).**

---

## 1. Record Master Data & Code Facts, Then Verify Against the Same Law

In real game backends, reward values live in **master data (JSON/CSV)** rather than hardcoded constants. Suppose the AI agent creates `data/season1_rewards.json` and the claim handler `src/reward_post.ts`:

```json
{
  "season": 1,
  "daily_cap": 1000,
  "base_gold": 600,
  "bonus_gold": 500
}
```

```ts
// src/reward_post.ts
import master from "../data/season1_rewards.json";

export function claimAll(isEventActive: boolean): number {
  const bonus = isEventActive ? master.bonus_gold : 0;
  return master.base_gold + bonus;
}
```

Because the master data sets `base_gold: 600` and `bonus_gold: 500`, an active event pays `1,100 G`—breaking the `1,000 G` daily cap.

The bundled skill `archsig-spec-check` records facts from both the master data and TypeScript code into an **ArchMap (`*.archmap`)** via `archsig record`, following two strict rules:

1. **Never inject conclusions** (record raw values like `base_gold = 600`, never `is_violation = true`).
2. **Always attach 1-based line anchors (`data/season1_rewards.json:2-5`, `src/reward_post.ts:4-7`) and provenance** (`static_analysis` vs. `llm_candidate`).

Running `archsig verify` with Day 5's `RewardRules`:

```sh
archsig verify --snapshot v_design --target RewardRules.within_cap -H
```

```text
[REFUTED] verify (h_ver_c1f67881923e) — exit 1
Summary: 1 invariant violation(s) found on snapshot `v_design`: invariant `RewardRules.within_cap` violated at p=@v_design/p1

Findings (1):
  1. [violation / blocking] invariant `RewardRules.within_cap` violated at p=@v_design/p1 (invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

ArchSig flags the exact invariant violation and points straight to `data/season1_rewards.json:2-5`.

---

## 2. What If Master Data and LLM Code Reading Disagree? (`triage`)

A fair question engineers always ask: **"What if the LLM misreads my code?"**

ArchSig never mixes mechanical facts (`static_analysis`) with tentative LLM interpretations (`llm_candidate`). Suppose static analysis reads `bonus_gold = 400` from the JSON master data, while the LLM infers `bonus_gold = 500` from the branching logic in `src/reward_post.ts`.

Running `archsig triage`:

```sh
archsig triage --snapshot v_impl_conflict --target RewardRules.within_cap -H
```

```text
[REFUTED] triage (h_tri_15de1fa3d62d) — exit 1
Summary: triage (v_impl_conflict): refuted (conflicts: 1, candidates: 1)

Findings (3):
  1. [conflict / blocking] minimal conflict among sources: candidate:v_impl_conflict:proposed:llm_post (multisource_conflict)
     at src/reward_post.ts:4-7 [proposed / llm_candidate]
  2. [conflict / warning] minimal conflict set involves unverified LLM candidate origin(s): ...
     priority=high_llm_candidate
  3. [conflict / warning] minimal candidate support requires verification: cand_0_sa_master (support_candidate)
     at data/season1_rewards.json:2-5 [observed / static_analysis]

Next Actions (1):
  - [ask_human: confirm_observation] options=[adopt_source, discard_candidate]
    resolve conflicting provenance sources detected by triage
```

ArchSig isolates the minimal conflicting set and ranks the unverified LLM reading (`high_llm_candidate`) at the top with exact line numbers. Instead of auditing the whole repo, a human compares `src/reward_post.ts:4-7` against `data/season1_rewards.json:2-5` and settles the ground truth.

---

## 3. Don't Just Report Bugs — Compute Minimal Repairs (`solve`)

Once the violation is confirmed, we reuse Day 5's permitted change (`RewardRules.tune_reward`) to compute valid fixes that keep `cap_gold = 1000` fixed:

```sh
archsig solve --change RewardRules.tune_reward \
  --snapshot v_design --target RewardRules.within_cap -H
```

```text
[ESTABLISHED] solve (h_sol_c29bf6f2ff9d) — exit 0
Summary: RewardRules.tune_reward: exact Q affine solution(s) found

Candidates (8):
  #0: [repair] db=-100, dn=0 (cost=4)
     changes: p1.base_gold=500, p1.bonus_gold=500
  #1: [repair] db=-101, dn=1 (cost=4)
     changes: p1.base_gold=499, p1.bonus_gold=501
  ...

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1, ...]
    multiple valid repair candidates exist; choose one to verify or apply
```

Every returned candidate has already passed independent algebraic re-evaluation (`verified=true`). Before editing `data/season1_rewards.json`, you can pre-verify the chosen handle:

```sh
archsig verify --on h_sol_c29bf6f2ff9d#0 --target RewardRules.within_cap -H
```

```text
[ESTABLISHED] verify (h_ver_9bb6f71c6522) — exit 0
Summary: all 1 invariant(s) established on `v_design` (1 assignment tuple(s) checked)
```

After applying the patch, record snapshot `v2`. Since Day 5 also defined `AltRewardRules` for comparison, select the invariant from the design we adopted.

```sh
archsig diff v_design v2 --target RewardRules.within_cap -H
```

Look for `invariant_fixed` to confirm that the cap violation is gone.

---

## 4. Beyond Numbers: Structural Rules in the Same Law

The same Law DSL also enforces structural game rules alongside numeric caps:

- **Conditional rules (`when`)**: Guard rules like "active events only" evaluate to `not_applicable` on non-matching quests instead of noisy false positives.
- **Dependency & layer graphs (`forall` / `arrow`)**: Enforce quest-unlock order (e.g., no Boss -> Tutorial inversion) or clean-architecture layer boundaries using the exact same `verify` and `solve` commands.

---

## 5. Scope and Limits

- **Model re-evaluation vs. real code verification**: `verified=true` on `solve` verifies the algebraic model, not the runtime execution. After applying a patch to source code, always run unit tests and re-verify a fresh snapshot.
- **Production code only**: Test files are excluded from `observed` facts so mocks and fixtures never pollute the architecture model.

---

## Summary and What's Next

In **Stage 2 (Implement & Repair)**, we reused Day 5's Law as-is to detect a violation (`verify`), isolate a static-vs-LLM reading conflict (`triage`), and compute a minimal repair (`solve`).

Now the code is green—and the AI agent eagerly adds a huge pile of unit tests to the PR, slowing down CI.

Tomorrow on **Day 7 — "[UC 3: Test Optimization] AI-Generated Tests Made CI Slow — How Far Can You Merge Tests Without Missing Bugs?"**, we use the exact same Reward Post's batch claim to show how test input design (`1, 3, 9, 27...`) lets you merge tests without losing fault diagnosis.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
