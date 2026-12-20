<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 9: UC 5 — Multi-Team & Multi-Language)
- Target audience: Engineers and architects managing parallel PRs from multiple teams or AI agents across multi-language microservices. Stands on its own without reading Days 5–8.
- Takeaways:
  1. Assembling observations across Go, TypeScript, and Rust services under one shared schema and Law (`compose --assemble`).
  2. Catching individually green PRs that violate a shared global budget when combined—before anyone hits Merge (`compose --merge`).
  3. "What else it can do": catching 3-way PR interference where every pair passes CI, and catching dormant split-PR sleeper wiring with `--dual-probe` before any trigger exists.
-->

# [UC 5: Teams & Multi-Language] Preventing "Green Alone, Broken Together" Merges

*How to assemble models across Go, TypeScript, and Rust services, catch parallel PR collisions before merging, and even expose 3-way interference and dormant split-PR wiring.*

> **ArchSig Advent Calendar 2026 — Day 9 (Practical Use Case 5: Teams & Multi-Language)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–8.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Three floating game-service workshop islands whose parallel PRs are intercepted before overflowing the shared backpack](../assets/archsig_advent_day09_cover.png)

Running multiple AI agents or teams in parallel accelerates delivery—and multiplies one of engineering's nastiest failures:

**"PR #1 is green. PR #2 is green. Zero Git merge conflicts. The second you merge both, production design breaks."** Even trickier: three PRs where every pair passes CI yet all three together break, or dormant wiring shipped behind a disabled feature flag in PR #1.

> **Storyline Position (Stage 5: Post-Hit Polyglot Microservices)**
> When services span Go, TypeScript, and Rust, no single language linter or type checker can see across the boundary.

---

## 1. The Scenario: Three Polyglot RPG Microservices

Our online RPG has grown into three services:

- **Reward Service (Go)**: `services/reward/reward.go`
- **Inventory Service (TypeScript)**: `services/inventory/bag.ts` (shared `bag_cap = 1200` split between `reward_slot` and `craft_slot`)
- **Economy Service (Rust)**: `services/economy/cap.rs`

Two teams open parallel PRs: Team A raises `reward_slot` (`500 -> 700`), while Team B raises `craft_slot` (`500 -> 600`). Both must respect the shared invariant `reward_slot + craft_slot <= bag_cap`. Because ArchSig has no language-specific parser, observations from Go, TypeScript, and Rust live in one shared schema and Law.

---

## 2. Step 1: Assemble Cross-Language Models (`compose --assemble`)

Each team observes only its own service (`v_go`, `v_ts`), and ArchSig joins them across the declared correspondence:

```sh
archsig compose --assemble \
  --correspondence GuildRules.reward_to_bag \
  --snapshots v_go,v_ts --join r1.player_id==i1.owner_id -H
```

---

## 3. Step 2: Catch Colliding PRs Before Merging (`compose --merge`)

Alone, Team A gives `700 + 500 = 1,200 <= 1,200` (`[ESTABLISHED]`) and Team B gives `500 + 600 = 1,100 <= 1,200` (`[ESTABLISHED]`). They touch separate fields, so Git merges cleanly. Merging their handles with `compose --merge` catches the collision beforehand:

```sh
archsig compose --merge h_sol_7dc4ec2e63ba#0 h_sol_bfe9ae12f08e#0 -H
```

```text
[REFUTED] compose (h_cmp_6bac6365c161) — exit 1
Summary: GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1

Findings (1):
  1. [obstruction / blocking] GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1 (merged_invariant_violated)
```

Unlike a GitHub Merge Queue—which fails late at merge time after spinning up heavy polyglot E2E environments—ArchSig catches the collision **at PR creation in tens of milliseconds with zero runtime environment**.

```text
Human: "Can we merge both the Go reward PR and TS craft PR before maintenance?"
AI (archsig-observe): runs `compose --merge` on both handles
ArchSig: `[REFUTED]` (`merged_invariant_violated` on `bag_budget`)
AI: "Both pass alone, but together they exceed the 1,200 bag cap. Which slot should we adjust?"
```

---

## 4. What Else It Can Do: 3-Way Interference & Dormant Split-PR Wiring

### (1) Every Pair Passes CI, Yet All Three Together Break (`compose --merge`)

This is the production version of Day 3's "Penrose stairs" (pairwise consistent, globally broken). Suppose three teams independently enable feature flags on a guild trade gateway (`cross_server`, `auto_approve`, `session_reuse`), governed by `cross_server * auto_approve * session_reuse == 0 mod 2` (enabling all three opens an item-duplication exploit). Every 2-PR pair passes CI, yet 3-way `compose --merge` stops the release:

```sh
# Pair (A + B) passes
$ archsig compose --merge h_sol_cb5ade1815bd#0 h_sol_team_b#0 -H
[ESTABLISHED] compose (h_cmp_b17cc115465a) — exit 0
Summary: merged 2 PR handles on snapshot `v0` (2 updated slot(s); all invariants verified)

# Triple (A + B + C) is blocked before merge
$ archsig compose --merge h_sol_cb5ade1815bd#0 h_sol_team_b#0 h_sol_team_c#0 -H
[REFUTED] compose (h_cmp_ce5ea890a27d) — exit 1
Summary: triple_lift merge across 3 PR handle(s): refuted
```

### (2) Catching Dormant Wiring Behind a Disabled Feature Flag in PR #1 (`--dual-probe`)

In trunk-based development, teams routinely merge preparatory PRs behind an OFF feature flag. Suppose PR #1 introduces a 2-stage shift pipeline (`stage1 -> stage2 -> pub_gold`) initialized to `0`, with the activation trigger planned for PR #2. Because all concrete values stay `0` across every execution length, **all tests and even standard `verify --all-words` pass (`exit 0`)**. Adding **`--dual-probe`** (which injects a symbolic infinitesimal perturbation to trace where changes propagate) immediately exposes the dormant path and exact step counts:

```sh
# Standard --all-words passes (concrete values stay 0 forever)
$ archsig verify --snapshot v_pr1 --target PipeIntegrity.pub_gold_unchanged \
  --all-words --entity SleeperSchema.RewardPipe -H
[ESTABLISHED] verify (h_ver_0c7152709b87) — exit 0
Summary: safe scheme established on `SleeperSchema.RewardPipe` (stabilizing_word_length m0=2)

# --dual-probe exposes the dormant propagation path in PR #1
$ archsig verify --snapshot v_pr1 --target PipeIntegrity.pub_gold_unchanged \
  --all-words --dual-probe --entity SleeperSchema.RewardPipe -H
[REFUTED] verify (h_ver_13e1f1a0f3e5) — exit 1
Summary: safe scheme refuted on `SleeperSchema.RewardPipe` (shortest counterexample word found, m0=2)

Findings (3):
  1. [counterexample / blocking] 双対数接プローブ `pipe1__dual_stage1` で一次非減性／反例語 [tick -> tick] を検出
     at sleeper.go:1-2 [observed / static_analysis]
  2. [counterexample / blocking] 双対数接プローブ `pipe1__dual_stage2` で一次非減性／反例語 [tick] を検出
     at sleeper.go:1-2 [observed / static_analysis]
```

| Check Scenario | Standard Unit / Pair CI | ArchSig |
| --- | :---: | :---: |
| Single PR (A, B, or C) | Pass | Pass |
| Any 2-PR Pair (A+B, B+C, A+C) | Pass | Pass |
| **3-Way Merge (A+B+C)** | Easy to miss | **Blocked by `triple_lift`** |
| **Dormant wiring behind OFF flag** | All tests pass | **Caught in PR #1 by `--dual-probe`** |

Beyond merging, teams can use `compose --migrate` to plan **zero-downtime staged rollouts** (verifying that mixed old-client / new-server transition states never break invariants), alongside `compose --visibility`, `triage --aliases`, and `compose --compare-reading`.

---

## 5. Scope and Limits

- **Guaranteed**: Deterministic merge and assembly checks across polyglot models against shared Laws.
- **Prerequisites**: Shared cross-service invariants and correspondences must be declared in Law. Runtime network races are outside static merge checks and are handled with TLA+ on Day 11.

---

## Wrap-Up & Next Up

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-observe` + `archsig-spec-check`
- **Prompt**: "Assemble our service observations and check whether these parallel PRs collide under `compose --merge`."
- **What to look at**: `merged_invariant_violated` / `triple_lift`, plus `--dual-probe` paths on flag-OFF prep PRs.

Today we tackled **multi-team, multi-language parallel development** with `compose --assemble`, `compose --merge`, 3-way interference checks, and `--dual-probe`.

Tomorrow on **Day 10 — "[UC 6: Legacy Code] Tackling Undocumented Legacy Code with Ariadne's Geometry"**, we face a 5-year-old undocumented legacy engine—computing the single cheapest slot to read next without reading the entire codebase, and reconstructing black-box combat logic from runtime logs.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
