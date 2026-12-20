<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 10: UC 6 — Legacy Codebase)
- Target audience: Engineers inheriting undocumented legacy codebases who cannot afford to read every line before making a safe fix. Stands on its own without reading Days 5–9.
- Takeaways:
  1. Verifying partial observations honestly (`undetermined`, never guessing `0`) and computing the minimal next slot to inspect (`plan-obs --from`).
  2. Splitting competing legacy interpretations at minimal investigation cost (`plan-obs --interpretation --adaptive`).
  3. Reconstructing a minimal state-transition model of a black-box routine from runtime logs (`plan-obs --from-trace`) and sharing the map via `archsig-visualize`.
-->

# [UC 6: Legacy Code] Tackling Undocumented Legacy Code with Ariadne's Geometry

*You don't have to read all 50,000 lines first: partial verification, minimal next-observation planning, and reconstructing black-box behavior from logs.*

> **ArchSig Advent Calendar 2026 — Day 10 (Practical Use Case 6: Legacy Code)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This article stands on its own—even if you haven't read Days 5–9.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![An RPG engineer carrying Ariadne's golden thread through a foggy legacy dungeon toward a single lit crystal pedestal](../assets/archsig_advent_day10_cover.png)

"Sure, Laws sound great for greenfield apps. What about my **5-year-old legacy codebase with zero documentation**?"

> **Storyline Position (Stage 6: Year-5 Legacy Codebase)**
> Asking a team to read and model tens of thousands of lines upfront is a non-starter. Applying Day 4's "solve locally" philosophy to reading order, ArchSig starts with what you already know, refuses to guess unread values, and computes **the single cheapest observation that settles your question**.

---

## 1. The Scenario: A 5-Year-Old Multi-Module Damage & Buff Engine

Imagine a sprawling combat engine accumulated over five years of RPG seasons—tens of thousands of lines across multiple modules, with no up-to-date spec. Reading every file before answering a single safety question is not an option.

Instead, we record only `base_atk = 100` from the entry module (`combat/damage_pipeline.py`) and leave a dozen cross-file modifiers (`hidden_buff`, `aura_mode`, event multipliers, VIP tiers) explicitly **unobserved (`missing`)**. All we want to know right now is whether `base_atk + hidden_buff <= 150` (`BuffRules.damage_capped`).

In real-world OSS validation on Python's `rq/rq` (`12,364` lines), this exact partial-observation workflow narrowed the required reading to just **52 lines (`0.42%` of the codebase)** to settle the verdict.

---

## 2. Step 1: Verify Without Reading Everything (`verify` -> `plan-obs --from`)

ArchSig never substitutes `0` for `missing`. Running `verify` returns **`[UNDETERMINED]` (exit `2`)**:

```sh
archsig verify --snapshot v_partial --target BuffRules.damage_capped -H
```

```text
[UNDETERMINED] verify (h_ver_831e3d87e767) — exit 2
Missing Slots (1):
  - @v_partial/c1 . hidden_buff (Z)

Next Actions (2):
  - [run_command] archsig plan-obs --from h_ver_831e3d87e767
    plan minimal observations to resolve missing dependencies
```

Following the `Next Actions` link:

```sh
archsig plan-obs --from h_ver_831e3d87e767 -H
```

```text
[ESTABLISHED] plan-obs (h_obs_e72da9e5fb15) — exit 0
Summary: plan-obs --from h_ver_831e3d87e767: 1 needed observation(s) on `v_partial`

Candidates (1):
  #0: [needed_observation] v_partial.c1.hidden_buff (cost=2)
```

Instead of auditing the whole module, the AI agent reads just the one file defining `hidden_buff`.

---

## 3. Step 2: Distinguish Competing Hypotheses Cheaply (`plan-obs --adaptive`)

Often two plausible theories exist: "Season 0 nerfed `hidden_buff` to `30` (safe)" vs. "an emergency maintenance rollback reverted it to `90` (broken)." Checking `hidden_buff` costs `2`, while tracing `aura_mode` costs `5`.

```sh
archsig plan-obs --interpretation buff_interp \
  --target BuffRules.damage_capped --adaptive -H
```

```text
[REFUTED] plan-obs (h_obs_c205b32f34ec) — exit 1
Summary: interpretation `buff_interp` failed robustness or observation sufficiency

Candidates (4):
  #0: [minimal_observation_set] c1.aura_mode (cost=5)
  #1: [minimal_observation_set] c1.hidden_buff (cost=2)
  ...
```

ArchSig confirms the two hypotheses disagree on safety and surfaces `c1.hidden_buff` (`cost=2`) as the cheapest decisive check. If zero interpretations match the recorded facts, it reports `undetermined` rather than falsely claiming "safe across all interpretations."

---

## 4. Step 3: Reconstruct Black-Box Behavior from Battle Logs (`plan-obs --from-trace`)

When source code is too tangled to read directly, record a few input/output traces from runtime logs (`[] => 0`, `[hit] => 1`, `[hit, hit] => 2`, `[hit, hit, hit] => 3`) and run:

```sh
archsig plan-obs --from-trace combat_log \
  --max-state-dim 2 --check-minimality -H
```

```text
[ESTABLISHED] plan-obs (h_obs_b2ac830da338) — exit 0
Summary: plan-obs --from-trace combat_log: established (reconstructed: 1)

Candidates (1):
  #0: [hankel_sort_realization] LegacyCombatSchema.ComboState (rank 2)
```

Here `rank 2` means the minimal model consistent with the logs needs just two internal states. Once you have a partial map, hand the workspace to the bundled **`archsig-observe`** and **`archsig-visualize`** skills to generate a **self-contained interactive HTML diagram** (zero external CDNs):

- **Bidirectional Layer 1 (code structure) ↔ Layer 2+ (Law boundaries, violations, and unobserved fog)**: click any boundary to jump straight to its real source lines.
- **Built-in 2–4 step guided tour** (Step 1: verified structure -> Step 2: unobserved fog -> Step 3: next line to read): lets new teammates grasp the map in one minute.

---

## 5. What Else It Can Do: Why Starting with a Cheap Question Beats Any Static Checklist

When hypotheses and inspection costs multiply, `plan-obs --adaptive` can beat static checklists in a counterintuitive way.

In a **static audit plan** (fixing all checks upfront), a cheap `cost=1` flag that cannot settle the root cause on its own never appears in any optimal checklist, forcing a heavier batch of checks (say, total cost `6`). Yet in an **adaptive decision tree (`--adaptive`)**, that exact `cost=1` check becomes the **optimal first question (the root)**, cutting worst-case total cost from `6` to `4` (**33% less effort**):

```mermaid
flowchart TD
  S["Static Checklist: Batch All Checks (Cost 6)"]
  A["Adaptive First Step: Cheap Check (Cost 1)"] -->|"Outcome A"| B["Inspect Target X Only (Cost 3 / Total 4)"]
  A -->|"Outcome B"| C["Inspect Target Y Only (Cost 3 / Total 4)"]
```

---

## 6. Scope and Limits

- **Honest unknowns**: Unread slots are never coerced to `0` or "safe."
- **Bounded trace realization**: `--from-trace` reconstructs the minimal linear state model consistent with your finite observed logs (`bounded=true`); it cannot guarantee unobserved edge cases (e.g., a special branch triggered only on hit #100).

---

## Summary and What's Next

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-observe` + `archsig-visualize`
- **Prompt**: "Don't read the whole legacy module—use `plan-obs` to find the single cheapest slot to inspect next, then visualize the map in HTML."
- **What to look at**: `[UNDETERMINED]` -> `plan-obs --from` candidates and the guided-tour HTML output.

Today we tackled undocumented legacy code step by step without reading everything upfront, using `undetermined` verdicts, adaptive observation planning, and log-based model reconstruction.

Tomorrow on **Day 11 — "[UC 7: Concurrency & State Machines] Model Checking Without Hand-Writing TLA+"**, we close the practical use-case track by fulfilling Day 2's promise: catching a peak-load lease-timeout + retry double-grant bug by auto-exporting `.tla` from our unified Law and ingesting TLC's results back cleanly.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
