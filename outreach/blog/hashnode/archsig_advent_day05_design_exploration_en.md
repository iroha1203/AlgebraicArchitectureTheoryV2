<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 5: UC 1 — Design Exploration)
- Target audience: Software engineers and tech leads using AI coding agents for design and implementation. No prior background in algebraic geometry or formal methods required.
- Takeaways:
  1. How one unified Law (properties that must hold) can stay alive across design, implementation, testing, and specification changes instead of becoming throwaway documentation.
  2. How to check why a proposal fails (`--why-not`), detect impossible constraints (`--diagnose`), and compare resilience to future requirements (`--future-req`) before writing a single line of production code.
  3. How the two-lane workflow (Human + AI Agent vs. ArchSig's SHIGURE Engine) reduces costly rework.
-->

# [UC 1: Design] Exploring Designs Before Writing Code — One Unified Law Across the Dev Cycle

*How to turn game-economy rules into a computable Law, diagnose broken proposals, and compare future-change resilience before writing a single line of production code.*

> **ArchSig Advent Calendar 2026 — Day 5 (Practical Use Case 1: Design)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. Days 5–11 cover practical use cases. This article stands on its own—even if you haven't read Day 4.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![RPG engineer and crystal robot exploring Reward Post designs before coding](../assets/archsig_advent_day05_cover.png)

In AI-driven development, it is tempting to say: "Let the AI build a prototype first, and fix whatever breaks later."

The problem is that if design rules contradict each other—or lock you into a rigid corner before the next feature lands—you end up rewriting both the code and the tests from scratch.

Across the next **four core days (Days 5–8)**, we will follow an online RPG's **Reward Post & Batch Claim system (QuestVault)** through one complete development cycle—using **the exact same unified Law** from design through implementation, testing, and specification changes.

Here is the shared map for the cycle:

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 1: Design (Day 5).**

---

## 1. The Scenario: Preventing Gold Duplication and Economy Collapse

Imagine an online RPG's "Reward Post." Players clear quests, rewards accumulate in their mailbox, and a "Claim All" button credits their wallet.

Every live-ops team fears two disasters: **infinite gold duplication bugs** and **breaking the daily reward cap**. Product hands over two clear requirements:

1. **Base reward plus event bonus must equal the daily cap (`1,000 G`).**
2. **When a future "Event Boost" campaign arrives, the design should adapt without breaking the cap.**

You don't need to hand-write math or DSL syntax. Just ask your AI agent using the bundled `archsig-design-explore` skill in plain English:

> "Compare Reward Post designs where base gold + bonus gold equals a fixed 1,000 G daily cap, and check whether the design survives a future event boost using `archsig-design-explore`."

The agent sets up a minimal **schema (`*.atoms`)** and **design Law (`*.law`)**:

```text
// schemas/quest_vault.atoms (excerpt)
schema QuestVaultSchema version 1 {
  entity RewardPost "daily quest reward post" {
    base_gold: Q "base quest reward";
    bonus_gold: Q "event bonus reward";
    cap_gold: Q "daily reward cap";
  }
}
```

```text
// laws/quest_vault.law (core unified Law)
law RewardRules using QuestVaultSchema {
  invariant required within_cap(p: RewardPost) {
    p.base_gold + p.bonus_gold == p.cap_gold
  }

  invariant optional future_event_boost(p: RewardPost, boost: Q) {
    p.base_gold - boost == 600
  }

  change tune_reward(p: RewardPost, db: Q, dn: Q) {
    fix p.cap_gold;
    allow p.base_gold = p.base_gold + db cost 1;
    allow p.bonus_gold = p.bonus_gold + dn cost 3;
  }

  change impossible_cut(p: RewardPost, db: Q) {
    fix p.cap_gold;
    fix p.bonus_gold;
    allow p.base_gold = p.base_gold + db;
    goal p.base_gold' <= 0;
  }
}

// Alternative for the design comparison
law AltRewardRules using QuestVaultSchema {
  invariant required within_cap(p: RewardPost) {
    p.base_gold + p.bonus_gold == p.cap_gold and p.base_gold == 700
  }
}
```

Separating **what must hold (`invariant`)** from **what may change (`change`)** is crucial. Without `fix p.cap_gold;`, an AI trying to "make the check pass" might silently raise the daily cap instead of adjusting the rewards.

---

## 2. Check 1: Ask Why a Proposal Fails (`--why-not`)

Suppose someone proposes `base_gold = 600` and `bonus_gold = 500` under a `1,000 G` cap in a draft master-data file (`data/season1_rewards.json`). Before writing application code, we ask ArchSig why that proposal is rejected:

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap \
  --why-not p1.base_gold=600,p1.bonus_gold=500 -H
```

```text
[REFUTED] solve (h_sol_6057bd83fff1) — exit 1
Summary: `RewardRules.tune_reward` rejected assignment (p1.base_gold=600, p1.bonus_gold=500): 1 violated constraint(s)

Findings (1):
  1. [violation / blocking] invariant `RewardRules.within_cap` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

Even with dozens of rules, `--why-not` evaluates every constraint without stopping early and reports every violated rule at once.

---

## 3. Check 2: Catch Impossible Requirements Early (`--diagnose`)

Worse than a bad proposal is an **unsatisfiable** requirement—for example, freezing both `bonus_gold` and `cap_gold` while demanding `base_gold <= 0`. Humans and LLMs can burn hours tweaking numbers in circles.

With `--diagnose`, ArchSig proves no solution exists and isolates the minimal conflicting rules:

```sh
archsig solve --change RewardRules.impossible_cut --snapshot v_design \
  --target RewardRules.within_cap --diagnose -H
```

```text
[REFUTED] solve (h_sol_482fc8182b93) — exit 1
Summary: RewardRules.impossible_cut: no rational halfspace solution exists (Farkas verified=true)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

The structured `Next Actions` tells the AI agent to stop guessing and ask a human whether to widen the change scope or relax an invariant.

---

## 4. Check 3: Compare Resilience to Future Changes (`--future-req`)

Now suppose we are choosing between two designs that both work today:

- **Current design (`RewardRules`)**: Keeps `base_gold + bonus_gold == cap_gold` while leaving both reward slots adjustable.
- **Alternative design (`AltRewardRules`)**: Hardcodes `base_gold == 700` to keep the spec "simpler."

Which design survives when `future_event_boost` arrives next season?

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap \
  --future-req RewardRules.future_event_boost --req-dir boost=1 \
  --compare-law AltRewardRules -H
```

```text
[ESTABLISHED] solve (h_sol_68804ce98ab8) — exit 0
Summary: RewardRules.tune_reward: first-order lift and smooth Fitting chart verified for future requirement `RewardRules.future_event_boost`

Findings (1):
  1. [obstruction / warning] ... AltRewardRules ... (future_req_lost_tangent_directions)
     detail: lost_tangent_count=1, name=AltRewardRules, new_tangent_dim=0, old_tangent_dim=1

Candidates (1):
  #0: [future_req_candidate] base (coker_dim=0, smooth=true, liftable=true, lost_dirs=1)
```

The verdict is crystal clear:

- **`RewardRules`**: `smooth=true, liftable=true` — adapts smoothly as `boost` changes.
- **`AltRewardRules`**: `new_tangent_dim=0` — hardcoding `base_gold == 700` eliminates the remaining degree of freedom (`lost_tangent_count=1`), leaving no room to absorb the future requirement.

---

## 5. Bonus Capability: Pre-Verify and Explain Any Candidate Offline via Handles

Run `solve` without `--why-not` to find allocations that meet the cap.

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap -H
```

Here `h_sol_c29bf6f2ff9d` identifies the solve result and `#0` selects its first candidate. Substitute the handle printed by your own run.

- **`archsig verify --on h_sol_c29bf6f2ff9d#0 --target RewardRules.within_cap -H`**: Pre-verify that applying the candidate satisfies `within_cap` before touching production files.
- **`archsig explain h_sol_c29bf6f2ff9d -H`**: Audit offline which observed facts, calculation backends, and independent re-evaluation checks produced that candidate.

```text
[ESTABLISHED] explain (h_sol_c29bf6f2ff9d) — exit 0
Summary: explained `h_sol_c29bf6f2ff9d` (solve, verdict=established, ir_sync=matched, verified=true)

1. Observed Facts & Sources (count=3/3, missing=0, scope=dependency_scoped, ir_sync=matched):
   - @v_design/p1.base_gold = 600 [observed / static_analysis] at data/season1_rewards.json:2-5
   - @v_design/p1.bonus_gold = 500 [observed / static_analysis] at data/season1_rewards.json:2-5
   - @v_design/p1.cap_gold = 1000 [observed / static_analysis] at data/season1_rewards.json:2-5
2. Applicability Checks (satisfied=true):
   - [PASS] algebraic_solve_reeval: verified 8 candidate(s)
3. Backends & Evidence Summary:
   - backend `shigure_solve`, `preservation` / certificate `affine_q`
```

Design rationale stays with your repo as checkable evidence instead of fading away in meeting notes.

---

## 6. Scope and Limits

- **What this guarantees**: Deterministic checking of contradictions, minimal conflicting rule sets, and first-order resilience over the algebraic model defined by your Law, backed by checkable `evidence`.
- **What this does not cover**: Unwritten product assumptions, runtime latency, or database throughput. It calculates strictly over the properties you declare in the Law.

---

## Summary and What's Next

Today, in **Stage 1 (Design)**, we wrote one unified Law (`RewardRules`) and used `--why-not`, `--diagnose`, and `--future-req` to validate our design before writing code.

Tomorrow on **Day 6 — "[UC 2: Implement, Verify & Repair] Observing Real Code Against the Same Law and Fixing Violations"**, an AI agent implements this design, and we use the **exact same `RewardRules`** to pinpoint a real bug, triage a conflict between static analysis and LLM reading, and compute a minimal repair.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
