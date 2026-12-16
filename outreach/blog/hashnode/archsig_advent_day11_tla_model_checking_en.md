<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 11: UC 7 — Concurrency & TLA+ Bridge)
- Target audience: Engineers dealing with race conditions, double-grant bugs, or deadlocks who want the power of TLA+ without hand-writing and dual-maintaining `.tla` models.
- Takeaways:
  1. Automatic boundary detection (`verify --all-words`) when numeric-guarded transitions exceed algebraic uniform bounds and require bounded model checking.
  2. Zero-handwriting TLA+ export (`tla export`) directly from the SSOT-backed unified Law.
  3. Clean ingestion of TLC counterexamples and bounded passes (`tla ingest`), strictly preserving `bounded=true` rather than falsely promoting bounded checks to universal proofs.
-->

# [UC 7: Concurrency & State Machines] Model Checking Without Hand-Writing TLA+

*How ArchSig automatically detects when numeric-guarded concurrency needs TLA+ (TLC), exports `.tla`/`.cfg` from your unified Law, and ingests counterexamples without dual maintenance.*

> **ArchSig Advent Calendar 2026 — Day 11 (Practical Use Case 7: Concurrency & State Machines)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This is the finale of our 7-day practical use-case track. It stands on its own—even if you haven't read earlier days.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Two hands simultaneously tapping Claim on phone and desktop while a crystal robot traces the repeated claim in a TLA+ timeline observatory](../assets/archsig_advent_day11_cover.png)

Back on Day 2, we argued that TLA+ is unmatched for catching concurrent race conditions and deadlocks—yet rarely adopted day-to-day because hand-writing and dual-maintaining a separate `.tla` model is too expensive.

Today we’ll catch a **repeat-claim bug** in our RPG Reward Post **without hand-writing a single line of TLA+**.

---

## 1. What Happens If You Tap "Claim All" Twice?

A player claims a reward on their phone, then taps "Claim All" on their PC and gets paid again. Even two consecutive taps on one device reproduce the bug. We model each claim as one atomic step and ask whether the balance can exceed `10`, starting from `gold = 6` and `post_open = true`. This model leaves out interleavings within a claim.

```text
law ConcurrencyRules using VaultConcSchema {
  invariant required no_gold_duplication(w: Wallet) {
    w.gold <= 10
  }

  operation claim(w: Wallet, amount: Z) when w.post_open and amount >= 1 {
    w.gold' = w.gold + amount;
  }
}
```

Notice the numeric guard `amount >= 1` inside `operation claim`.

---

## 2. Step 1: ArchSig Detects the Model-Checking Boundary Automatically

First, we run `archsig verify --all-words` as usual:

```sh
archsig verify --snapshot v0 \
  --target ConcurrencyRules.no_gold_duplication \
  --all-words --entity VaultConcSchema.Wallet -H
```

```text
[UNDETERMINED] verify (h_ver_aae21c06442e) — exit 2
Summary: guarded operation(s) [ConcurrencyRules.claim] depend on unbounded numeric/non-finite state in guard or branch; uniform word-length bound does not exist (Prop 24.7)

Next Actions (1):
  - [run_tla] archsig tla export --snapshot v0 --law-module ConcurrencyRules --out .archsig/tla/run1 --create-parents
    guarded operation requires TLA+ bounded model checking
```

Guards using only `Bool` or finite enums stay completely inside the pure-Rust engine. The moment an unbounded numeric comparison (`amount >= 1`) appears, ArchSig refuses to guess, explicitly returns `[UNDETERMINED]` (`guarded_operation_requires_model_check`), and hands you the exact `tla export` command.

---

## 3. Step 2: Export `.tla` / `.cfg` Directly from Your Unified Law (`tla export`)

Specify finite exploration bounds and export:

```sh
archsig tla export --law-module ConcurrencyRules --snapshot v0 \
  --bound gold=0..12 --param claim.amount=1..4 --out tla_out --overwrite -H
```

```text
[ESTABLISHED] tla export (h_tla_22518e660f49) — exit 0
Summary: exported TLA+ module `ConcurrencyRules_v0` (2 variables, 1 actions, 1 invariants, finite_model_bounded)
```

ArchSig generates `.tla`, `.cfg` (with deadlock checking enabled by default), and `tla-mapping.json` automatically:

```tla
---- MODULE ConcurrencyRules_v0 ----
EXTENDS Integers
VARIABLES gold, post_open
vars == <<gold, post_open>>
TypeOK == /\ gold \in 0..12 /\ post_open \in BOOLEAN
Init == /\ gold = 6 /\ post_open = TRUE
Action_claim ==
  \E amount \in 1..4 :
  /\ (post_open /\ (amount >= 1))
  /\ gold' = (gold + amount)
  /\ UNCHANGED <<post_open>>
Next == \/ Action_claim
Spec == Init /\ [][Next]_vars
Inv_no_gold_duplication == (gold <= 10)
====
```

Zero hand-written TLA+. Zero dual maintenance.

---

## 4. Step 3: Ingest TLC Counterexamples and Bounded Passes (`tla ingest`)

One counterexample TLC can find is `6 → 7 → 11`. After the first claim adds `1`, `post_open` is still true. Another claim adds `4` and breaks the cap. We feed the log back into ArchSig.

```sh
archsig tla ingest \
  --mapping tla_out/tla-mapping.json --tlc-log tlc-ce.log \
  --map maps/vault_conc.archmap --snapshot tla_ce \
  --record-entity VaultConcSchema.TlcCheckRecord -H
```

```text
[REFUTED] tla ingest (h_tla_af14cbf30c5c) — exit 1
Summary: TLC found counterexample violating `ConcurrencyRules.no_gold_duplication` -> snapshot `tla_ce`

Next Actions (1):
  - [run_command] archsig verify --snapshot tla_ce
    independently verify original Law against ingested counterexample primitive values
```

`tla ingest` writes back only the **raw counterexample state values** (`gold = 11, post_open = true`)—never conclusion labels—so `archsig verify --snapshot tla_ce` independently re-verifies the original Law:

```text
[REFUTED] verify (h_ver_c738a8402f8b) — exit 1
Summary: 1 invariant violation(s) found on snapshot `tla_ce`: invariant `ConcurrencyRules.no_gold_duplication` violated at w=@tla_ce/w1_ce
```

Even better, if TLC hits the edge of your declared finite bound (`TypeOK`), ArchSig refuses to confuse that with a Law violation—returning **`[UNDETERMINED]` (`tla_bound_exceeded`)** and asking you to widen `--bound`:

```text
[UNDETERMINED] tla ingest (h_tla_14b36ebe5dc0) — exit 2
Summary: TLC exceeded TypeOK bound -> snapshot `tla_bound` (not a Law refutation)
```

Let’s check the cap and close the post in the same step that credits the wallet. That leaves no enabled action after the claim, so TLC reports `Deadlock reached` with its default settings. Since the closed post is an intended terminal state, we model it explicitly with a `done` action that leaves the state unchanged.

```text
operation claim(w: Wallet, amount: Z) when w.post_open and amount >= 1 and w.gold + amount <= 10 {
  w.gold' = w.gold + amount;
  w.post_open' = false;
}

operation done(w: Wallet) when not w.post_open {
  w.gold' = w.gold;
}
```

Replace `claim` in `ConcurrencyRules` with these two operations, export again with the same bounds, and rerun TLC. Run `tla ingest` with the updated mapping, `--tlc-log tlc-pass.log` and `--snapshot tla_pass`. This time the check passes.

```text
[ESTABLISHED] tla ingest (h_tla_7edb21a570f8) — exit 0
Summary: TLC bounded pass (bounded_vars=2) for `ConcurrencyRules_v0` -> snapshot `tla_pass`

Scope: bounded_model_check | backends=[tla_bridge] | bounded=true | verified=true
```

---

## 5. Discipline: A Bounded Pass Is Not an Unbounded Proof

Look at `bounded=true` and `Next Actions`: ArchSig explicitly records that TLC verified only the declared bounds (`gold=0..12`, `amount=1..4`) and never silently promotes a finite check into an unconditional universal proof.

---

## Wrapping Up the Practical Track — And Tomorrow's Special!

That completes our 7-day practical use-case track:

- **Days 5–8 (Core Cycle)**: One unified Law carried across Design, Implementation & Repair, Test Optimization, and Spec Change & Refactoring.
- **Days 9–11 (Advanced)**: Multi-language parallel PR merging, undocumented legacy code, and zero-handwriting TLA+ model checking.

After seven days of serious engineering, tomorrow we switch gears for a fun special: **Day 12 — "ArchSig Cup: Turns Out ArchSig Can Do Card Magic and Compose Music Too"**—where four independent AI agents used **unmodified ArchSig v0.6.0** as an algebraic-geometry calculator to invent a card trick, rewrite drum grooves, and solve just-intonation harmony puzzles!

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
