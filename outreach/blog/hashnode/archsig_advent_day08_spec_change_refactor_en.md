<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 8: UC 4 — Spec Change & Refactoring)
- Target audience: Engineers and tech leads deciding whether a specification change or internal refactor can preserve the current architecture or requires going back to design. Stands on its own without reading Days 5–7.
- Takeaways:
  1. Keeping source code as SSOT: safely tracking line shifts (`lock --relocate`) and isolating impacted Laws (`diff --impact`).
  2. Branch A (Keep the design): verifying that an internal storage refactor preserves public API behavior (`compose --internal-replace`).
  3. Branch B (Redesign): catching a 3-player raid-split integer impossibility (`mod 9` obstruction even though rational spreadsheets pass) via `solve --diagnose --rational-relax`, looping cleanly back to Day 5's design phase.
  4. "What else it can do": proving when messy boundary-isolated modules carry no cross-team cost ("leave them alone") and catching hidden wiring skew left behind after deleting temporary events.
-->

# [UC 4: Spec Change & Refactor] Keep the Current Design, or Go Back to Design?

*How ArchSig tracks code freshness, proves internal refactors preserve public APIs, and catches integer spec impossibilities before you waste a sprint.*

> **ArchSig Advent Calendar 2026 — Day 8 (Practical Use Case 4: Spec Change & Refactor)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–7.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Split-path crossroads: internal chest refactoring vs. looping back to design](../assets/archsig_advent_day08_cover.png)

The hardest call in software engineering arrives with a major spec change or refactor:

- **"Can we keep the current design and handle this with an internal rewrite + tests?"**
- **"Or does the new requirement break the current architecture so we must loop back to design?"**

Get this wrong, and you either hit a dead end mid-sprint or subtly break a public API in production.

![One Unified Law Across the Entire Dev Cycle (Human + AI vs. ArchSig)](../assets/archsig_advent_uc_cycle_en.png)

> **Storyline Position (Stage 4: Season 2 Major Update)**
> Season 2 brings two major requests to our online RPG's Reward & Economy backend (QuestVault)—and ArchSig decides which branch to take.

```mermaid
flowchart LR
  Req["Season 2 Request"] --> Check["ArchSig Pre-Check"]
  Check -->|"internal-replace PASS"| Keep["Branch A: Keep Design (Internal rewrite -> Day 7 Tests)"]
  Check -->|"diagnose Z unsolvable"| Redesign["Branch B: Redesign (Loop back to Day 5 Design)"]
```

---

## 1. Staying Fresh When Code Moves (`status --freshness` -> `lock --relocate`)

Traditional formal methods break the moment someone adds two comment lines to a file. ArchSig treats source code as the single source of truth (SSOT) and tracks line ranges and excerpt hashes in `archsig.lock`:

1. `archsig status --freshness` separates pure line shifts (`line_shifted`) from real content edits (`stale_content`).
2. `archsig lock --relocate` safely follows pure line shifts automatically (while stopping on modified content for explicit review).
3. `archsig diff --impact --changed <file>` extracts only the Law declarations affected by the edit.

Adding two comment lines to `src/post_storage.ts`:

```text
$ archsig status --freshness -H
[REFUTED] status — exit 1
Findings (2):
  1. [violation / blocking] anchor `src/post_storage.ts:2-4` shifted to 4-6 (line_shifted)

$ archsig lock --relocate -H
[ESTABLISHED] lock — exit 0
Summary: relocated 1 anchor(s), skipped 0
```

In day-to-day work, you don't run `lock --relocate` manually after every comment edit: the bundled `archsig-diff-check` SKILL runs freshness checks and safe relocations automatically on PR creation, pausing for human review only when actual content changes. Because ArchSig is a single native binary with incremental caching, checks like `verify` and `compose --internal-replace` finish in **tens of milliseconds (~40–55 ms)** locally with byte-identical results whether cached or `--no-cache`.

---

## 2. Branch A (Keep the Design): Proving an Internal Storage Refactor Is Safe

Season 2's first request is an internal refactor: shrinking DB storage without forcing a client update or app-store review by migrating from a flat counter (`legacy_counter`) to 2-unit bundles (`bundle_slots`, modeled over `Q` / 2-unit steps) while keeping the public client API (`claimed_gold`, `remaining_quota`) completely unchanged.

First, test a broken rewrite (`SlotPostLayoutBroken`) that accidentally changes the total quota to `1200`:

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutBroken \
  --snapshot v_post -H
```

```text
[REFUTED] compose (h_cmp_36f8696422c6) — exit 1
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutBroken`: refuted
```

Now test the valid rewrite (`SlotPostLayoutValid`):

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutValid \
  --snapshot v_post -H
```

```text
[ESTABLISHED] compose (h_cmp_db6e9a03b549) — exit 0
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyPostLayout` and `SlotPostLayoutValid`
```

With public API equivalence proven (and optionally checked with `verify --closed-scope`), you can proceed confidently into the internal rewrite and Day 7's test phase.

---

## 3. Branch B (Back to Design): When Spreadsheets Pass (`Q`) but Integer Gold Fails (`Z`)

Season 2's second request is a new spec: split a `100 G` 3-player raid loot pool **exactly in whole-gold integers (`Z`)** with no remainder bucket (`3 * r.share == r.pool`). Rounding down triggers player support tickets ("missing gold"), while rounding up mints free gold on every raid.

In a design spreadsheet or floating-point prototype (`Q`), `33.33... G` looks fine. Run `archsig solve --diagnose --rational-relax`:

```sh
archsig solve --change RaidSplitRules.adjust_share \
  --target RaidSplitRules.equal_three_split \
  --snapshot v_raid --diagnose --rational-relax -H
```

```text
[REFUTED] solve (h_sol_48c55096efcb) — exit 1
Summary: RaidSplitRules.adjust_share: no integer repair exists under Z SNF exact arithmetic

Findings (3):
  1. [realization / info] 有理緩和参考解（Z 判定とは厳密分離）: ds=1/3 (rational_relaxation_comparison)
  3. [obstruction / blocking] 有理可解・整数不可解障害
     （mod 3^2 = 9 で局所非可解、SNF合意=true） (integer_prime_power_unsolvable)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

ArchSig cleanly separates the rational reference (`ds = 1/3` over `Q`) from the exact integer verdict (**unsolvable over `Z` due to a `mod 3^2 = 9` obstruction**). Rather than papering over the gap with `Math.round` and shipping a 1 G discrepancy bug, you loop directly back to Day 5's design phase to introduce a guild remainder pool.

---

## 4. What Else It Can Do: Knowing What NOT to Refactor & Catching Deleted-Event Aftereffects

Two more strategic refactoring decisions fall out of the same engine:

- **Proving when NOT to refactor**: Even if a legacy item-aggregation module looks messy under static complexity metrics, if `compose --internal-replace` and `diff --impact` prove it is completely sealed behind its public API boundary, it adds no ongoing cost to other teams—meaning you can leave it alone and spend refactoring budget where internal details actually leak across boundaries.
- **Catching hidden wiring skew from 100% deleted temporary events**: If a permanent feature was built while a temporary event froze the standard pipeline, and the event code was later **100% deleted**, today's `verify` can still be green while an asymmetric fallback wiring remains—causing the next season's feature to spike 5x in repair cost. Using `solve` and `--future-req`, you can calculate the exact break-even point (how many upcoming features it takes) to pay back a cleanup refactor.

---

## 5. Core Cycle Complete — Next Up: Applied Days (Days 9–11)

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-diff-check`
- **Prompt**: "Check whether this internal refactor preserves our public API and whether the new integer spec is feasible using `archsig-diff-check`."
- **What to look at**: `compose --internal-replace` verdict and the rational vs. integer split under `--rational-relax`.

Our four core days have closed one full loop on a single unified Law: Design (Day 5) -> Implement & Repair (Day 6) -> Test Optimization (Day 7) -> Spec Change & Refactor (Day 8).

Tomorrow on **Day 9 — "[UC 5: Team & Multi-Language] Stopping PRs That Pass Individually Yet Break on Merge"**, we scale up to parallel Go, TypeScript, and Rust teams—catching cross-service merge collisions before pressing merge, plus 3-way interference where every pair passes CI and dormant split-PR wiring caught by `--dual-probe`.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
