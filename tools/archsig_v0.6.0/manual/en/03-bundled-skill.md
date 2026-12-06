# Chapter 3: Using the Bundled SKILL (`archsig-observe`)

This chapter explains how ArchSig's bundled AI agent SKILL (`skills/archsig-observe/`) works, how responsibilities are split between humans and AI agents, how to frame tasks, and what happens at the four human decision points.

---

## 3.1 Why the Bundled SKILL Is the Primary Interface

ArchSig's binary is a language-agnostic computation engine. Reading source code in context to author accurate ArchMaps and Laws—and translating computed solutions back into real code edits—is handled by an AI agent guided by the bundled SKILL and reviewed by humans.

The bundled `skills/archsig-observe/` package gives your AI agent an end-to-end operating discipline:

- Read implementation usage context and construct well-typed Atom definitions, Laws, and ArchMaps with source provenance.
- Leverage existing static analysis tools for mechanically verifiable facts (`static_analysis`) and pair them with LLM reading (`llm_candidate`) for design intent.
- Select the right commands (out of 11) and queries (out of 44) for your goal and drive the `archsig` binary deterministically.
- Verify source freshness, compute impact scopes, and run post-change re-verification.
- Stop and return explicit options to a human whenever a specification or design decision is required.

---

## 3.2 Bundled SKILL Directory Layout

```text
skills/archsig-observe/
├── SKILL.md                  # Entrypoint instructions for the AI agent
├── agents/
│   └── openai.yaml           # Agent metadata manifest
├── references/               # Phase-specific reference guides (7 documents)
│   ├── cli-workflow.md       # All 11 subcommands, flags, exit codes, reason codes, limits
│   ├── inputs-and-dsl.md     # 3 input schemas, Law DSL, SHIGURE declarations, auto-conversion
│   ├── shigure-routing.md    # Purpose-based routing across all 44 queries & common pitfalls
│   ├── observation-discipline.md  # Context reading, bidirectional evidence checks, partial/revision rules
│   ├── static-analysis-intake.md  # Static analyzer integration & conflict prioritization procedure
│   ├── tla-bridge.md         # Bidirectional TLA+ (TLC) export & ingest workflow
│   └── common-loop.md        # Stepwise repair loop, team assembly, and reobserve --alignment
├── scripts/
│   ├── verify-assets.sh      # End-to-end verification script for bundled assets
│   └── run-common-loop.sh    # Runnable repair-loop and assembly example script
└── assets/                   # Minimal fictional examples and fixtures
```

Point your AI agent to `SKILL.md` as its entrypoint; it loads individual files under `references/` on demand according to the task phase.

---

## 3.3 Framing Tasks with the 4-Tuple

Before invoking the agent, organize your request into four items to keep modeling focused and avoid unnecessary boilerplate:

| Component | What to specify | Example |
| --- | --- | --- |
| **1. Current implementation** | Target repository, pinned revision (commit/branch), and relevant modules or operations | Order checkout and cancellation under `services/order/` on latest `main` |
| **2. Rules (Laws) to preserve** | Specifications, requirements, design/coding conventions, or behavior that must hold before and after changes | Cancelled orders must never be charged; inventory reservations must match order state |
| **3. Allowed changes** | Operations, parameters, or representation rules the agent is permitted to vary (keep semantic laws fixed) | Only state-transition guards and retry-limit parameters may be changed |
| **4. Goal condition** | What you want to verify, migrate toward, or solve | Check whether adding a tentative-hold status preserves all existing invariants |

---

## 3.4 The Standard Four-Step SKILL Workflow

```text
Step 1: Formulate the 4-tuple and pin the target scope & revision
    │
    ▼
Step 2: Read usage context and author/update the three core inputs
  - Run available static analysis tools for mechanical facts (static_analysis)
  - Supplement specification intent, usage context, and Laws via LLM reading (llm_candidate)
  - Record disagreements in Snapshot.candidates instead of silently overwriting
  - Pin schema digests with archsig digest
    │
    ▼
Step 3: Run the verification, computation, and freshness loop
  - archsig check              -> Static validation (syntax, types, digests, references)
  - archsig inspect            -> Inspect declarations, subjects, and missing slots
  - archsig run                -> Execute selected queries (--out saves full results)
  - archsig inspect --result   -> Extract specific answers and full evidence
  - archsig evidence --all     -> Verify file SHA-256 and UTF-8 byte spans against disk
    │
    ▼
Step 4: Interpret results, apply changes, analyze impact, and re-verify
  - Resolve undetermined by observing missing slots or tuning resource limits
  - After applying code edits, run impact to identify affected rules and queries
  - Re-observe the new revision as a separate snapshot and compare with reobserve
```

---

## 3.5 The Four Human Decision Points

While the AI agent automates observation and CLI execution, it always escalates four kinds of decisions to a human:

| Decision point | When it triggers | Human decision required |
| --- | --- | --- |
| **1. Adopting rules (Laws)** | An undocumented convention or implementation pattern is found | Decide whether it should become a mandatory `law required`, stay `law optional`, or remain an observation only. |
| **2. Confirming critical readings** | Multiple code interpretations remain and change the verdict, or an `llm_candidate` decides the outcome | Check the source code and specification, then confirm the true fact (recorded as `human_adopted` in a new snapshot). |
| **3. Revising constraints on `refuted`** | No solution exists within the current preserved rules and allowed changes | Decide which constraint, rule, or allowed-change boundary to revise (the agent must not weaken rules on its own). |
| **4. Choosing among multiple solutions** | Multiple valid repair candidates, minimal change scopes, or observation plans exist | Pick the preferred option based on maintainability, implementation cost, and operational trade-offs. |

---

## 3.6 Quality Checklist for Reviewing Agent Output

When reviewing work produced with the bundled SKILL, verify that these non-negotiable rules were followed:

1. **No conclusion injection**: Raw ArchMap values and Law identifiers do not contain pre-baked verdicts (like `is_violation = true` or `has_obstruction`).
2. **No fabricated defaults for missing data**: Unobserved fields are omitted rather than filled with `0`, `false`, `[]`, or `none`.
3. **Clear provenance separation**: `llm_candidate` hypotheses were not silently promoted to `human_adopted` or confirmed facts before verification.
4. **Conflicts preserved**: Disagreements between static analysis, LLM reading, and specs were kept in `Snapshot.candidates` for prioritization rather than overwritten.
5. **Test code excluded**: Test suites and runtime logs were not mixed into `observed` implementation snapshots.
6. **Separate snapshots across revisions**: Post-change facts were recorded in a new snapshot (or `base` delta snapshot) and compared via `reobserve` rather than overwriting the old snapshot.
7. **Model re-evaluation separated from code verification**: Solutions verified in the mathematical model were applied to real code, tested, and re-verified on the new revision.

---

Previous: [Chapter 2: Quickstart](02-quickstart.md) | [Index](README.md) | Next: [Chapter 4: Inputs, Outputs & How to Read Results](04-inputs-and-outputs.md)
