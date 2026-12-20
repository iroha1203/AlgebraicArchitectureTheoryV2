<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Engineering / Practical article (ArchSig Advent Calendar 2026 — Day 11: UC 7 — Concurrency & TLA+ Bridge)
- Target audience: Engineers dealing with race conditions, lease-timeout double grants, or deadlocks who want the power of TLA+ without hand-writing and dual-maintaining `.tla` models.
- Takeaways:
  1. Automatic boundary detection (`verify --all-words`) when numeric-guarded transitions exceed algebraic uniform bounds and require bounded model checking.
  2. Zero-handwriting TLA+ export (`tla export`) directly from the SSOT-backed unified Law for a realistic lease-timeout + retry reward worker.
  3. Clean ingestion of TLC counterexamples and bounded passes (`tla ingest`), strictly preserving `bounded=true` rather than falsely promoting bounded checks to universal proofs.
  4. "What else it can do": catching non-deadlock softlocks (infinite loops that can never reach the goal) and dynamic resource-loop collapse where statically valid patches drain an in-game economy in 4 steps.
-->

# [UC 7: Concurrency & State Machines] Model Checking Without Hand-Writing TLA+

*How ArchSig detects when lease-timeout concurrency needs TLA+ (TLC), exports `.tla`/`.cfg` from your unified Law, and ingests counterexamples without dual maintenance.*

> **ArchSig Advent Calendar 2026 — Day 11 (Practical Use Case 7: Concurrency & State Machines)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**. This is the finale of our 7-day practical use-case track. It stands on its own—even if you haven't read earlier days.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![Two hands simultaneously tapping Claim on phone and desktop while a crystal robot traces the repeated claim in a TLA+ timeline observatory](../assets/archsig_advent_day11_cover.png)

Back on Day 2, we argued that TLA+ is unmatched for catching concurrent race conditions and deadlocks—yet rarely adopted day-to-day because hand-writing and dual-maintaining a separate `.tla` model is too expensive.

> **Storyline Position (Stage 7: Event Launch 18:00 Peak-Load Outage)**
> Today we fulfill Day 2's promise: catching a **peak-load lease-timeout + retry double-grant bug** in our RPG reward worker **without hand-writing a single line of TLA+**.

```mermaid
sequenceDiagram
  participant AI as AI Agent (SKILL)
  participant AS as ArchSig (Unified Law)
  participant TLC as TLC Model Checker
  AI->>AS: verify --all-words
  AS-->>AI: [UNDETERMINED] + Next Actions: run_tla
  AI->>AS: tla export (auto-generate .tla / .cfg)
  AI->>TLC: run bounded model check
  TLC-->>AI: counterexample trace (tlc-ce.log)
  AI->>AS: tla ingest -> verify (re-check on original Law)
```

---

## 1. The Scenario: Lease Timeout Meets Automatic Retry

Real backend double-grant bugs rarely reproduce in quiet staging tests—they trigger at **18:00 on major event launch** when a DB spike slows down a worker, its **lease expires (`lease_ttl == 0`)**, a retry (or second-device tap) gets queued, and both the original worker and the retry finish.

Instead of dual-maintaining a separate `.tla` file, you simply add transitions to the **exact same unified Law used across Days 5–8** (drafted from code by the bundled SKILL), getting static checks, repair, and TLA+ export from one source of truth:

```text
law LeaseClaimRules using WorkerConcSchema {
  invariant required no_double_grant(w: ClaimWorker) {
    w.gold <= 10
  }

  operation start_claim(w: ClaimWorker) when not w.worker_active and not w.retry_queued {
    w.worker_active' = true;
    w.lease_ttl' = 2;
  }

  operation tick_timeout(w: ClaimWorker) when w.worker_active and w.lease_ttl >= 1 {
    w.lease_ttl' = w.lease_ttl - 1;
  }

  operation requeue_on_timeout(w: ClaimWorker) when w.worker_active and w.lease_ttl == 0 and not w.retry_queued {
    w.retry_queued' = true;
  }

  operation finish_primary(w: ClaimWorker, amount: Z) when w.worker_active and amount >= 1 {
    w.gold' = w.gold + amount;
    w.worker_active' = false;
  }

  operation finish_retry(w: ClaimWorker, amount: Z) when w.retry_queued and amount >= 1 {
    w.gold' = w.gold + amount;
    w.retry_queued' = false;
  }
}
```

---

## 2. Step 1: ArchSig Automatically Detects When TLA+ Is Needed

Run `archsig verify --all-words` as usual:

```sh
archsig verify --snapshot v0 \
  --target LeaseClaimRules.no_double_grant \
  --all-words --entity WorkerConcSchema.ClaimWorker -H
```

```text
[UNDETERMINED] verify (h_ver_13c80954f9bd) — exit 2
Summary: guarded operation(s) [LeaseClaimRules.finish_primary, LeaseClaimRules.finish_retry,
  LeaseClaimRules.requeue_on_timeout, LeaseClaimRules.tick_timeout]
  depend on unbounded numeric/non-finite state in guard or branch;
  uniform word-length bound does not exist (Prop 24.7)

Next Actions (1):
  - [run_tla] archsig tla export --snapshot v0 --law-module LeaseClaimRules --out .archsig/tla/run1 --create-parents
    guarded operation requires TLA+ bounded model checking
```

For `Bool`/enum guards (like Day 6's buff ordering), ArchSig decides directly in pure Rust. The moment numeric comparison guards (`lease_ttl >= 1`, `amount >= 1`) appear, it honestly returns `[UNDETERMINED]` and hands off to `archsig tla export`:

```text
Human: "Can our reward worker ever double-grant under peak-load retries?"
AI (archsig-observe): runs `verify --all-words`
ArchSig: `[UNDETERMINED]` + `Next Actions: [run_tla] archsig tla export ...`
AI: "Numeric guards require bounded model checking. Exporting `.tla` and running TLC now."
```

---

## 3. Step 2: Export `.tla` / `.cfg` Directly from Your Unified Law (`tla export`)

```sh
archsig tla export --law-module LeaseClaimRules --snapshot v0 \
  --bound gold=0..14 --bound lease_ttl=0..2 \
  --param finish_primary.amount=3..4 --param finish_retry.amount=3..4 \
  --out tla_out --overwrite -H
```

```text
[ESTABLISHED] tla export (h_tla_aacb574935e5) — exit 0
Summary: exported TLA+ module `LeaseClaimRules_v0` (4 variables, 5 actions, 1 invariants, finite_model_bounded)
```

With zero hand-written TLA+, ArchSig generates a complete 4-variable, 5-action `LeaseClaimRules_v0.tla`, `.cfg`, and `tla-mapping.json` synchronized to your SSOT Law.

---

## 4. Step 3: Ingest TLC Counterexamples and Bounded Passes (`tla ingest`)

TLC discovers a 7-step trace (`start_claim -> tick_timeout x 2 -> requeue_on_timeout -> finish_primary(gold=9) -> finish_retry(gold=12)`). Ingesting the TLC log back into ArchSig writes the raw counterexample state into `.archmap` so ArchSig's own `verify` can confirm the violation independently:

```sh
archsig tla ingest \
  --mapping tla_out/tla-mapping.json --tlc-log tlc-ce.log \
  --map maps/worker.archmap --snapshot tla_ce -H
```

```text
[REFUTED] tla ingest (h_tla_d6a8e491d801) — exit 1
Summary: TLC found counterexample violating `LeaseClaimRules.no_double_grant` -> snapshot `tla_ce`
```

```text
$ archsig verify --snapshot tla_ce --target LeaseClaimRules.no_double_grant -H
[REFUTED] verify (h_ver_6617b05ba0c6) — exit 1
Summary: 1 invariant violation(s) found on snapshot `tla_ce`: invariant `LeaseClaimRules.no_double_grant` violated at w=@tla_ce/w1_ce
```

After adding an idempotency guard and lease fencing, re-running `tla export` -> TLC -> `tla ingest` yields a clean bounded pass:

```text
[ESTABLISHED] tla ingest (h_tla_87bbb50ab3d1) — exit 0
Summary: TLC bounded pass (bounded_vars=4) for `LeaseClaimRules_v0` -> snapshot `tla_pass`

Scope: bounded_model_check | backends=[tla_bridge] | bounded=true | verified=true
```

---

## 5. What Else It Can Do: Non-Deadlock Softlocks & Resource-Loop Collapse

- **Softlocks that slip past `CHECK_DEADLOCK`**: In dungeon puzzles (water switches + consumable keys) or billing flows, a player can keep taking actions forever (not a deadlock) while being permanently locked out of reaching the goal. A two-stage `verify --all-words` pipeline extracts the exact trap region over arbitrary step counts and lets `solve` synthesize the minimal door/latch fix.
- **Statically green patches that drain an economy in 4 steps**: In a closed in-game resource loop, a minimal-cost `solve` patch can pass static `verify --on` 100%—yet passing that handle straight into **`archsig tla export --on h_sol_...#0`** before editing code reveals that the active loop drains to `0` in 4 dynamic steps while total mass stays `12` (`active 3 + other 4 + trapped 5 = 12` -> `2 + 3 + 7 = 12` -> `0 + 0 + 12 = 12`). Adding a single linear safety invariant to the Law lets static `solve` reject every collapsing candidate upfront.

---

## 6. Strict Discipline: Bounded Pass != Universal Proof

Notice `bounded=true` in the output above. TLC proved that no invariant violation or deadlock occurs **within the declared bounds** (`gold = 0..14`, `lease_ttl = 0..2`, `amount = 3..4`). ArchSig never silently upgrades a bounded model check into an unconditional proof.

---

## Wrap-Up & Next Up: Special Event Tomorrow!

### Try It in 1 Minute (Bundled SKILL Prompt)

- **SKILL**: `archsig-observe` + `archsig-spec-check`
- **Prompt**: "Verify these concurrent state transitions and automatically export to TLA+ if bounded model checking is needed."
- **What to look at**: `[UNDETERMINED]` -> `run_tla` handoff and `bounded=true` on `tla ingest`.

That wraps up our 7-day **Practical Use Cases** track (Days 5–11): one unified Law across Design, Implementation, Testing, and Refactoring (Days 5–8), followed by Multi-Team Merges, Legacy Code, and TLA+ Model Checking (Days 9–11).

Tomorrow on **Day 12 — "ArchSig Cup: Turns Out ArchSig Can Do Card Magic and Compose Music"**, four AI agents realize ArchSig is an algebraic-geometry calculator and build card tricks, drum grooves, and just-intonation canons with **zero changes to ArchSig v0.6.0**!

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
