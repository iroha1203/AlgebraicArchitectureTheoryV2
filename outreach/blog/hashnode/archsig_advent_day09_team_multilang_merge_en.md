<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 9: UC 5 — Multi-Team & Multi-Language)
- Target audience: Engineers and architects managing parallel PRs from multiple teams or AI agents across multi-language microservices. Stands on its own without reading Days 5–8.
- Takeaways:
  1. Assembling observations across Go, TypeScript, and Rust services under one shared schema and Law (`compose --assemble`).
  2. Catching two individually green PRs that violate a shared global budget when combined—before anyone hits Merge (`compose --merge`).
  3. Extending team checks to cross-service ID aliasing (`triage --aliases`) and zero-downtime staged rollouts (`compose --migrate`).
-->

# [UC 5: Teams & Multi-Language] Preventing "Green Alone, Broken Together" Merges

*How to assemble models across Go, TypeScript, and Rust services and catch parallel PR collisions before merging.*

> **ArchSig Advent Calendar 2026 — Day 9 (Practical Use Case 5: Teams & Multi-Language)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–8.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Three floating game-service workshop islands whose parallel PRs are intercepted before overflowing the shared backpack](../assets/archsig_advent_day09_cover.png)

Running multiple AI agents or teams in parallel accelerates delivery—and multiplies one of engineering's nastiest failures:

**"PR #1 is green. PR #2 is green. Zero Git merge conflicts. The second you merge both, production design breaks."**

When services span Go, TypeScript, and Rust, no single language linter or type checker can see across the boundary.

---

## 1. The Scenario: A 3-Service, Multi-Language RPG Backend

Our online RPG has grown into three services:

- **Reward Service (Go)**: `services/reward/reward.go`
- **Inventory Service (TypeScript)**: `services/inventory/bag.ts` (shared `bag_cap = 1200`, split between `reward_slot` and `craft_slot`)
- **Economy Service (Rust)**: `services/economy/cap.rs`

Two teams (or two AI agents) open parallel PRs:

- **Team A**: Raise `reward_slot` from `500` to `700` (`GuildRules.pr_team_a`).
- **Team B**: Raise `craft_slot` from `500` to `600` (`GuildRules.pr_team_b`).

Both are bound by a shared global budget Law (`GuildRules.bag_budget`): **`reward_slot + craft_slot <= bag_cap` (`1200`)**.

Mark `bag_budget` as `required`. Declare `reward_target` and `craft_target` as `optional` so each team can select its own goal with `--target`.

Because ArchSig is language-agnostic, Go, TypeScript, and Rust facts all land in the same schema and Law.

---

## 2. Step 1: Assemble Per-Team Models (`compose --assemble`)

Each team observes only its own service (`v_go`, `v_ts`). `archsig compose --assemble` stitches them into one global model along the declared `correspondence`:

```sh
archsig compose --assemble \
  --correspondence GuildRules.reward_to_bag \
  --snapshots v_go,v_ts --join r1.player_id==i1.owner_id -H
```

---

## 3. Step 2: Catch the Collision Before Merging (`compose --merge`)

First, solve for each team's goal separately.

```sh
# Team A PR
archsig solve --change GuildRules.pr_team_a --target GuildRules.reward_target --snapshot v_ts -H
# -> [ESTABLISHED] solve (h_sol_7dc4ec2e63ba) — changes: i1.reward_slot=700

# Team B PR
archsig solve --change GuildRules.pr_team_b --target GuildRules.craft_target --snapshot v_ts -H
# -> [ESTABLISHED] solve (h_sol_bfe9ae12f08e) — changes: i1.craft_slot=600
```

Now check each candidate against the shared budget. Use the handles returned by your own `solve` runs.

```sh
archsig verify --on h_sol_7dc4ec2e63ba#0 --target GuildRules.bag_budget -H
archsig verify --on h_sol_bfe9ae12f08e#0 --target GuildRules.bag_budget -H
```

Team A uses `700 + 500 = 1,200` slots and Team B uses `500 + 600 = 1,100`. **Both checks pass.** The PRs even touch different fields. What happens when we run `archsig compose --merge`?

```sh
archsig compose --merge h_sol_7dc4ec2e63ba#0 h_sol_bfe9ae12f08e#0 -H
```

```text
[REFUTED] compose (h_cmp_6bac6365c161) — exit 1
Summary: GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1

Findings (1):
  1. [obstruction / blocking] GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1 (merged_invariant_violated)
```

ArchSig blocks the merge before it happens: `700 + 600 = 1,300 > 1,200` violates `bag_budget`.

---

## 4. Four More Team-Scale Superpowers

- **Missing Visibility Detection (`archsig compose --visibility`)**: Finds the minimal extra field teams must expose when current public APIs leave blind spots that hide merge conflicts.
- **Safe ID / Alias Unification (`archsig triage --aliases`)**: Checks whether two IDs from different services can safely be unified without breaking public behavior or preconditions.
- **Zero-Downtime Staged Rollouts (`archsig compose --migrate`)**: Computes whether a multi-step migration plan exists under per-step change-width limits.
- **Coarse-vs-Fine Spec Comparison (`archsig compose --compare-reading`)**: Checks whether a coarse design spec misses guard slip-throughs present in a finer implementation model.

---

## 5. Scope and Limits

- **What this guarantees**: Deterministic cross-language assembly and pre-merge conflict detection over shared Laws.
- **What this requires**: Cross-service invariants and correspondences must be declared in shared Laws. Runtime network latency and distributed race conditions are outside static/structural merge checks (see Day 11 for concurrent state checking with TLA+).

---

## Summary and What's Next

Today we stopped two individually green PRs from breaking a shared cross-service invariant before merge using `compose --assemble` and `compose --merge`.

Tomorrow on **Day 10 — "[UC 6: Legacy Code] Tackling Undocumented Legacy Code (Ariadne's Geometry)"**, we face a 5-year-old codebase with zero specs—showing how to verify without reading everything, compute the single cheapest file to inspect next, and reconstruct a black-box state machine from battle logs.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
