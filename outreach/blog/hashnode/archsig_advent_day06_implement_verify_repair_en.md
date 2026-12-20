<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 6: UC 2 — Implement, Verify, Repair)
- Target audience: Engineers delegating implementation to AI coding agents who want deterministic cross-file spec verification and minimal repair loops. Stands on its own without reading Day 5.
- Takeaways:
  1. Reusing the exact Law written at design time to pinpoint cross-file violations spanning master data and application code with 1-based line anchors (`record` -> `verify`).
  2. Keeping `static_analysis` facts strictly separate from `llm_candidate` readings and prioritizing conflicts for human review (`triage`).
  3. Closing the loop from violation detection to minimal repair (`solve` -> `verify --on` -> `diff`).
  4. "What else it can do": catching order-dependent buff bugs with `--all-words` shortest counterexample sequences, and catching rounding-error-hiding wrappers that pass surface tests.
-->

# [UC 2: Implement & Repair] Observing Real Code Against One Law and Fixing Violations

*How to reuse your design Law without rewriting it—catching cross-file implementation bugs, triaging LLM reading conflicts, and computing minimal repairs.*

> **ArchSig Advent Calendar 2026 — Day 6 (Practical Use Case 2: Implement, Verify & Repair)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Day 5.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Repairing an overflowing RPG reward chest by inspecting master data and code](../assets/archsig_advent_day06_cover.png)

AI coding agents produce implementation code in seconds. Individual files often look clean and pass type checks, yet **combining master data with calculation logic can silently break economy invariants**, or an agent can misread a branch condition.

> **Storyline Position (Stage 2: Right Before Season 1 Launch)**
> Yesterday on Day 5, we captured QuestVault's rules in a single **Law (`RewardRules`)**. Today, **without changing a single line of that Law**, we catch a classic pre-launch mismatch between designer-supplied master data and server logic, triage an LLM reading conflict, and compute a minimal repair.

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

**Today we are at Stage 2: Implement & Repair (Day 6).**

---

## 1. Record Master Data and Code as Raw Facts (`record` -> `verify`)

In game backends, base rewards and caps live in **master data (JSON)** while event bonuses and guild tax logic live in **application code (TypeScript)**. Suppose the AI agent implemented these two files:

```json
// data/season1_rewards.json
{
  "season": 1,
  "daily_cap": 1000,
  "season_budget": 600,
  "base_gold": 700
}
```

```ts
// src/guild_economy.ts
import master from "../data/season1_rewards.json";

export function computeSeasonPayout(isEventActive: boolean) {
  const eventBonus = isEventActive ? 550 : 0;
  const guildTax = 150;
  return master.base_gold + eventBonus - guildTax;
}
```

Neither file has a syntax or type error on its own. Together, however, an active event violates both `payout_balance` (`700 + 550 - 150 = 1,100 != 1,000`) and `economy_sink` (`550 + 150 = 700 != 600`).

The bundled `archsig-spec-check` SKILL records raw facts from both files into an **ArchMap (`*.archmap`)** under two strict rules:

1. **Never write conclusions like "violated"**—only raw observed facts (`base_gold = 700`, `event_bonus = 550`).
2. **Always attach 1-based file line ranges (`data/season1_rewards.json:2-5`, `src/guild_economy.ts:4-8`) and provenance (`static_analysis` vs. `llm_candidate`)**.

Now run `archsig verify` against the exact same `RewardRules` from Day 5:

```sh
archsig verify --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[REFUTED] verify (h_ver_06ca3b533373) — exit 1
Summary: 2 invariant violation(s) found on snapshot `v_design`: invariant `RewardRules.payout_balance` violated at p=@v_design/p1

Findings (2):
  1. [violation / blocking] invariant `RewardRules.payout_balance` violated at p=@v_design/p1 (invariant_violated)
     at src/guild_economy.ts:4-8 [observed / static_analysis]
     at data/season1_rewards.json:2-5 [observed / static_analysis]
  2. [violation / blocking] invariant `RewardRules.economy_sink` violated at p=@v_design/p1 (invariant_violated)
     at src/guild_economy.ts:4-8 [observed / static_analysis]
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

ArchSig flags both violations with **exact line anchors across both files**. Given the same input, the result is byte-for-byte deterministic. (Throughout this series we pass `-H` for human-readable output; dropping `-H` emits single-line JSON with exit codes `0` pass / `1` violation / `2` undetermined for CI and AI pipelines.)

---

## 2. What If Static Analysis and LLM Reading Disagree? (`triage`)

Teams rightly ask: **"What happens when an LLM misreads a code branch?"**

ArchSig never mixes verified `static_analysis` facts with `llm_candidate` readings. Suppose static analysis of the master config shows `base_gold = 800, event_bonus = 400, guild_tax = 200` (consistent), while an LLM reading of `src/guild_economy.ts:4-8` proposes `event_bonus = 550`. Run `archsig triage`:

```sh
archsig triage --snapshot v_impl_conflict \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[REFUTED] triage (h_tri_91f0425dd67d) — exit 1
Summary: triage (v_impl_conflict): refuted (conflicts: 1, candidates: 1)

Findings (2):
  1. [conflict / blocking] minimal conflict among sources: candidate:v_impl_conflict:proposed:llm_code (multisource_conflict)
     at src/guild_economy.ts:4-8 [proposed / llm_candidate]
  2. [conflict / warning] minimal conflict set involves unverified LLM candidate origin(s):
     candidate:v_impl_conflict:proposed:llm_code (conflict_set)
     at src/guild_economy.ts:4-8 [proposed / llm_candidate]
     priority=high_llm_candidate

Next Actions (1):
  - [ask_human: confirm_observation] options=[adopt_source, discard_candidate]
    resolve conflicting provenance sources detected by triage
```

ArchSig isolates the minimal conflicting set and puts the unverified LLM candidate (`high_llm_candidate`) at the top of the human review queue—so you only inspect `src/guild_economy.ts:4-8` instead of re-reading the whole repository.

---

## 3. Don't Stop at Detection — Compute and Pre-Verify a Minimal Repair (`solve` -> `verify --on` -> `diff`)

Unlike a linter that stops at "broken," ArchSig reuses `RewardRules.tune_economy` from Day 5 to compute valid fixes that preserve both `daily_cap` and `season_budget`:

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

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1, #2, #3, #4, #5, #6, #7]
    multiple valid repair candidates exist; choose one to verify or apply
```

Candidate `#3` fixes both invariants with a **single-line edit** (`event_bonus: 550 -> 450`) without touching master data. Pre-verify the candidate before editing files (using your own handle):

```sh
archsig verify --on h_sol_268f83634795#3 \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

After updating `src/guild_economy.ts` and recording snapshot `v2`, confirm recovery with `archsig diff`:

```sh
archsig diff v_design v2 \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[ESTABLISHED] diff (h_dif_d111aa3d2cf8) — exit 0
Summary: diff v_design -> v2: established (changed slots: 1, findings: 3)

Findings (3):
  1. [migration_step / info] changed `p1.event_bonus` (slot_changed)
     detail: after=450, before=550, field=event_bonus, subject=p1
  2. [migration_step / info] invariant `RewardRules.payout_balance` now established (invariant_fixed)
  3. [migration_step / info] invariant `RewardRules.economy_sink` now established (invariant_fixed)
```

---

## 4. What Else It Can Do: Role Permissions, Order-Dependent Buff Bugs & Error-Hiding Wrappers

ArchSig is not limited to arithmetic. The exact same Law workflow verifies **non-arithmetic rules (role permissions, state tags, and dependencies)** alongside numeric invariants:

```text
data Role "actor permission role" { Player "general"; GuildMaster "guild leader"; Admin "ops admin"; }

invariant required only_admin_edits_tax(a: TaxEditAction) {
  a.actor_role == Role.Admin and a.approved == true
}
```

Beyond permissions, it also catches subtle bugs that slip past surface tests—like an **order-dependent buff bug** that accidentally lets players one-shot a raid boss (`percent -> fixed` yields `200 * 1.5 + 100 = 400`, whereas `fixed -> percent` yields `450`). Running `archsig verify --all-words` synthesizes the exact shortest failing call sequence:

```sh
archsig verify --snapshot v_buff \
  --target BuffOrderRules.expected_final_atk \
  --all-words --entity QuestVaultSchema.BuffCalc -H
```

```text
[REFUTED] verify (h_ver_146e744e5674) — exit 1
Summary: finite-control safe scheme refuted on `QuestVaultSchema.BuffCalc` (shortest counterexample word found across 4 location(s), m0=2)

Findings (1):
  1. [counterexample / blocking] 初期状態 `b1` で最短反例語 [apply_fixed -> apply_pct] を検出 (safe_scheme_counterexample_word)
     at src/buff_order.ts:2-3 [observed / static_analysis]
```

Similarly, even if a UI wrapper hides 1 G rounding discrepancies (`Math.abs(diff) <= 1 ? 0 : diff`) so surface tests stay green, checking internal conservation Laws exposes the discrepancy immediately. And if multiple AI agents disagree with a biased majority vote, `triage` isolates the minimal conflicting set against the domain Law rather than trusting majority rule.

---

## 5. Scope and Guarantees

- **Model verification vs. real code**: `verified=true` on `solve` proves the candidate satisfies the targeted constraints in the model. Always run your test suite and re-observe the patched code with `verify`.
- **Observe production code only**: Never record test mocks as `observed` facts, so model observations stay faithful to production behavior.

---

## Wrap-Up & Next Up

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-spec-check`
- **Prompt**: "Verify our config and implementation against the Law with `archsig-spec-check`, and propose minimal repair candidates."
- **What to look at**: Cross-file line anchors from `verify`, `high_llm_candidate` in `triage`, and ranked repairs from `solve`.

Today we completed **Stage 2 (Implement, Verify & Repair)**: reusing Day 5's exact Law to catch cross-file violations, triage LLM reading conflicts, compute minimal repairs, and even synthesize shortest counterexample sequences for buff-ordering bugs.

Tomorrow on **Day 7 — "[UC 3: Test Optimization] AI Wrote Too Many Tests and CI Is Slow — How Far Can You Compress Them Without Missing Bugs?"**, we show how to select, prune, and synthesize tests—including how a non-commutative probe can distinguish retry races from double-loop bugs from a single integer output.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
