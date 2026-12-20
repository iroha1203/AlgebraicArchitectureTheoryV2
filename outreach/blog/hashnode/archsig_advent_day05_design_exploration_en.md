<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 5: UC 1 — Design Exploration)
- Target audience: Software engineers and tech leads using AI coding agents for design and implementation. No prior background in algebraic geometry or formal methods required.
- Takeaways:
  1. How one unified Law (properties that must hold) stays alive across design, implementation, testing, and specification changes instead of becoming throwaway documentation.
  2. How to enumerate every violated constraint (`--why-not`), diagnose seemingly reasonable yet contradictory product requirements before coding (`--diagnose`), and compute valid design candidates (`solve`, `verify --on`, `explain`).
  3. "What else it can do": catching design rigidity where well-meaning defensive checks added by AI pass all current tests while collapsing future change freedom to zero (`--future-req --compare-law`).
-->

# [UC 1: Design] Exploring Designs Before Writing Code — One Unified Law Across the Dev Cycle

*How to turn coupled game-economy rules into a computable Law, catch impossible proposals before coding, and verify that defensive checks do not lock you out of future extensions.*

> **ArchSig Advent Calendar 2026 — Day 5 (Practical Use Case 1: Design)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. Days 5–11 cover practical use cases. This article stands on its own—even if you haven't read Day 4.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![RPG engineer and crystal robot exploring Reward Post designs before coding](../assets/archsig_advent_day05_cover.png)

In AI-driven development, it is tempting to say: "Let the AI build a prototype first, and fix whatever breaks later."

When multiple business rules interact, however, proposals that look reasonable individually can silently contradict each other—or **pass 100% of today's tests while a single "helpful" defensive check added by AI locks you out of next season's update**. Unit tests only report that one specific case failed; ArchSig proves before you write a single line of code whether any solution exists at all and how much room remains for future changes.

> **Storyline Position (Stage 1: Pre-Launch Design Review)**
> Across the next **four core days (Days 5–8)**, we follow an online RPG's **Reward & Economy backend (QuestVault)** from pre-launch design through Season 2—using **the exact same unified Law** across the entire cycle.

Here is the shared map for the cycle:

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 1: Design (Day 5).**

---

## 1. The Scenario: Coupled Rules in an Online RPG Economy

Picture the reward backend for an online RPG. Players receive a base quest reward plus a seasonal event bonus, while a guild tax flows into the guild economy sink.

The rules that protect the in-game economy form a **coupled system**, not a single arithmetic check:

1. **Player payout balance (`payout_balance`)**: `base_gold + event_bonus - guild_tax == daily_cap` (`1,000 G`)
2. **Seasonal economy sink (`economy_sink`)**: `event_bonus + guild_tax == season_budget` (`600 G`)
3. **Future extensibility**: Next season's collaboration boost (`boost`) should fit cleanly without breaking the core architecture.

You describe these rules in plain English to your AI agent (using the bundled `archsig-design-explore` SKILL). You never have to hand-write math symbols or DSL boilerplate:

> "Let's compare reward economy designs with `archsig-design-explore`. Base reward plus event bonus minus guild tax must equal the 1,000 G daily cap, event bonus plus guild tax must equal the 600 G season budget, and we want to survive a future collaboration boost."

The agent scaffolds a **schema (`*.atoms`)** and a **unified Law (`*.law`)**:

```text
// schemas/quest_vault.atoms (excerpt)
schema QuestVaultSchema version 1 {
  entity RewardEconomy "season reward and guild economy" {
    base_gold: Q "base quest reward";
    event_bonus: Q "event bonus reward";
    guild_tax: Q "guild economy sink";
    daily_cap: Q "daily payout cap";
    season_budget: Q "combined event + guild budget";
  }
}
```

```text
// laws/quest_vault.law (core unified Law)
law RewardRules using QuestVaultSchema {
  invariant required payout_balance(p: RewardEconomy) {
    p.base_gold + p.event_bonus - p.guild_tax == p.daily_cap
  }

  invariant required economy_sink(p: RewardEconomy) {
    p.event_bonus + p.guild_tax == p.season_budget
  }

  invariant optional future_collab_boost(p: RewardEconomy, boost: Q) {
    p.event_bonus - boost == 400
  }

  change tune_economy(p: RewardEconomy, db: Q, de: Q, dg: Q) {
    fix p.daily_cap;
    fix p.season_budget;
    allow p.base_gold = p.base_gold + db cost 1;
    allow p.event_bonus = p.event_bonus + de cost 2;
    allow p.guild_tax = p.guild_tax + dg cost 3;
  }

  change impossible_promo(p: RewardEconomy, db: Q, de: Q, dg: Q) {
    fix p.daily_cap;
    fix p.season_budget;
    allow p.base_gold = p.base_gold + db;
    allow p.event_bonus = p.event_bonus + de;
    allow p.guild_tax = p.guild_tax + dg;
    goal p.base_gold' >= 700;
    goal p.event_bonus' >= 500;
  }
}
```

Notice how **what must hold (`invariant`)** is separated from **what may be adjusted (`change`)**. Without `fix p.daily_cap;` and `fix p.season_budget;`, an AI asked to "make the numbers work" might silently raise the cap itself.

---

## 2. Check 1: Ask Why a Proposal Fails All at Once (`--why-not`)

Suppose a design review proposes `base_gold = 700`, `event_bonus = 550`, `guild_tax = 150`. Before writing any code, check it with `archsig solve --why-not`:

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --why-not p1.base_gold=700,p1.event_bonus=550,p1.guild_tax=150 -H
```

```text
[REFUTED] solve (h_sol_7b12aa7fe028) — exit 1
Summary: `RewardRules.tune_economy` rejected assignment (p1.base_gold=700, p1.event_bonus=550, p1.guild_tax=150): 2 violated constraint(s)

Findings (2):
  1. [violation / blocking] invariant `RewardRules.payout_balance` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
  2. [violation / blocking] invariant `RewardRules.economy_sink` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

Instead of stopping at the first failure, `--why-not` lists every violated rule—showing immediately that the proposal breaks both `payout_balance` (`1,100 != 1,000`) and `economy_sink` (`700 != 600`).

---

## 3. Check 2: Catch Impossible Requirements Before Coding (`--diagnose`)

The most expensive design meetings happen when requirements look plausible on their own, yet have **zero valid solutions** once combined.

Suppose economy planners (strictly defending the `1,000 G` daily cap and `600 G` season budget) and event designers (demanding headline rewards) collide and hand engineering this spec:

> "Keep the `1,000 G` daily cap and `600 G` season budget, while guaranteeing **at least `700 G` base reward and at least `500 G` event bonus**—just absorb the difference in guild tax."

At a glance, it sounds like you could tweak `guild_tax` to make it fit. Algebraically, however, combining the two invariants yields `base_gold = 400 + 2 * guild_tax`, while `event_bonus >= 500` forces `guild_tax <= 100`—capping `base_gold` at `600`.

Running `--diagnose` proves infeasibility with a Farkas certificate and isolates the **irreducible infeasible subset (IIS)**:

```sh
archsig solve --change RewardRules.impossible_promo --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --diagnose -H
```

```text
[REFUTED] solve (h_sol_dce37f8fcb3d) — exit 1
Summary: RewardRules.impossible_promo: no rational halfspace solution exists (Farkas verified=true)

Findings (1):
  1. [obstruction / blocking] 有理半空間制約は矛盾しています
     （IIS: RewardRules.economy_sink_t0_0, RewardRules.payout_balance_t0_1, goal_0_t0_ineq_0, goal_1_t0_ineq_1）
     (farkas_halfspace_infeasible)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

Because `Next Actions` emits `ask_human: review_constraints_or_scope`, the AI agent stops futile parameter-tweaking in one turn and escalates clearly:

```text
Human: "Can we fit base >= 700 and event >= 500 under cap 1000 and budget 600?"
AI (archsig-design-explore): updates Law and runs `solve --diagnose`
ArchSig: `[REFUTED]` + `Next Actions: [ask_human: review_constraints_or_scope]`
AI: "No solution exists (base gold caps at 600). Should we widen the budget or lower one target?"
```

---

## 4. Check 3: Generate Candidates, Pre-Verify, and Record Offline Evidence (`solve` -> `verify --on` -> `explain`)

Removing `--why-not` lets ArchSig compute valid parameter allocations:

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[ESTABLISHED] solve (h_sol_268f83634795) — exit 0
Summary: RewardRules.tune_economy: exact Q affine solution(s) found

Candidates (8):
  #0: [repair] db=-2, de=-99, dg=-1 (cost=6)
     changes: p1.base_gold=698, p1.event_bonus=451, p1.guild_tax=149
  ...
  #3: [repair] db=0, de=-100, dg=0 (cost=6)
     changes: p1.base_gold=700, p1.event_bonus=450, p1.guild_tax=150
```

Because 3 variables with 2 equations leave 1 degree of freedom, ArchSig presents multiple valid candidates—such as `#3`, which fixes both invariants by adjusting only `event_bonus` to `450`.

Using the returned handle (substitute your own handle from the output):

- **`archsig verify --on h_sol_268f83634795#3 --target RewardRules.payout_balance --target RewardRules.economy_sink -H`** pre-verifies the virtual candidate before editing any file.
- **`archsig explain h_sol_268f83634795 -H`** queries offline which observed facts, solver backends, and re-evaluation checks produced the decision.

---

## 5. What Else It Can Do: Catching Rigid Designs Caused by AI's "Helpful" Defensive Checks (`--future-req`)

Here is where ArchSig's algebraic kernel goes far beyond a static validator.

In AI-assisted workflows, agents often add local defensive assertions "just to be safe"—for example, locking `guild_tax == 200` (`RigidRewardRules.ai_defensive_tax_lock`) to match Season 1's numbers.

**For Season 1, both `RewardRules` and `RigidRewardRules` pass 100% of unit tests.**

Yet when next season's collaboration boost (`future_collab_boost`) arrives, which design actually survives? Compare them before writing code using `--future-req` and `--compare-law`:

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --future-req RewardRules.future_collab_boost --req-dir boost=1 \
  --compare-law RigidRewardRules -H
```

```text
[ESTABLISHED] solve (h_sol_bf59ab10ea29) — exit 0
Summary: RewardRules.tune_economy: first-order lift and smooth Fitting chart verified for future requirement `RewardRules.future_collab_boost`

Findings (1):
  1. [obstruction / warning] 理論比較 `RigidRewardRules` により 1 本の接方向が失われます (future_req_lost_tangent_directions)
     detail: lost_tangent_count=1, name=RigidRewardRules, new_tangent_dim=0, old_tangent_dim=1

Candidates (1):
  #0: [future_req_candidate] base (coker_dim=0, smooth=true, liftable=true, lost_dirs=1)
```

The contrast is sharp:

- **`RewardRules`**: `smooth=true, liftable=true` — adapts smoothly as `boost` varies.
- **`RigidRewardRules`**: `new_tangent_dim=0` — that single well-meaning defensive check collapses the remaining degree of freedom from `1` to `0`, **locking the design in place** before the next feature even starts.

---

## 6. Scope and Guarantees

- **Guaranteed**: Deterministic enumeration of violated constraints, Farkas-verified minimal conflict sets (IIS), and exact tangent-space resilience checks over the declared Law, backed by offline-verifiable evidence.
- **Not guaranteed**: Unwritten product intentions, runtime latency, or database load. ArchSig computes strictly over the architectural properties explicitly captured in your Law.

---

## Wrap-Up & Next Up

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-design-explore`
- **Prompt**: "Check whether our proposed design rules contradict each other or lock out future updates using `archsig-design-explore`."
- **What to look at**: `IIS` (minimal conflicting rules) and `lost_tangent_count` under `--future-req`.

Today we completed **Stage 1 (Design)**: authoring one unified Law (`RewardRules`), diagnosing contradictory requirements before coding, and checking whether defensive constraints lock out future evolution.

Tomorrow on **Day 6 — "[UC 2: Implement & Repair] Observing Real Code Against One Law and Fixing Violations"**, an AI agent implements this design across master data and TypeScript code—and we reuse **the exact same `RewardRules`** to pinpoint cross-file bugs, triage LLM reading conflicts, and compute minimal repairs.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
