---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Docs Overview — ArchSig v0.6.1"
heading: "ArchSig v0.6.1 Documentation"
eyebrow: "DOCS // OVERVIEW"
description: "Complete technical manual and reference for ArchSig v0.6.1: core concepts, Unified DSL & I/O, 13 practical use cases, 6-outcome TLA+ bridge, all 16 CLI commands, and troubleshooting."
order: 210
llmsLabel: "ArchSig Docs Overview (EN)"
---

> **What you will learn**: This page maps out all 6 technical references for ArchSig v0.6.1 so you can jump straight to the right guide. Use it to see how the docs fit together and pick the shortest path for your task.

ArchSig v0.6.1 is a single-binary Rust CLI powered by the **SHIGURE engine**. External observation (static analyzers, runtime traces, AI coding agents, or engineers) records source-anchored facts into `.archmap`; ArchSig then computes strictly over those observations and your Laws—checking business specs, production hardening profiles, and architecture rules, deriving Law-driven QA test specifications, pinpointing missing observations instead of guessing, computing minimal or batch repairs when rules break, converging multi-observer conflicts, verifying multi-PR merges, and optionally bridging to TLA+ (TLC).

## Documentation Map

| Section | Focus | What You Will Find |
| --- | --- | --- |
| [Concepts & Discipline](concepts/) | Core model & verdicts | The 3-layer model, 6 core terms, three-valued verdicts (`established` / `refuted` / `undetermined`), provenance rules, `archsig.lock`, and scope limits |
| [Unified DSL & I/O](dsl/) | File formats & outputs | `archsig.workspace`, `*.atoms`, `*.law` (all 7 primitives), `*.archmap`, `archsig.lock`, exact numbers (`Z`, `Q`, `Fp(p)`), `archsig.response/1`, all 10 exit codes, and `-H` / `evidence.json` |
| [Use Cases](use-cases/) | 13 practical playbooks | Three-stage workflows from everyday spec checks, layered architecture, and PR diffs through Law-driven QA, cross-domain hardening, coupled repairs, 3-branch PR merges, staged rollouts, and TLA+ model checking |
| [TLA+ Bridge](tla/) | Bounded model checking | Two-way `archsig tla export` and `archsig tla ingest`, `archsig.tla-mapping/1`, 6 correspondence kinds (including liveness & bound diagnostics), `proof_scope.bounded = true`, and fail-closed checks |
| [CLI & Query Reference](cli/) | Command reference | All 16 CLI commands, 20 global flags, automatic solver routing, handle chaining (`h_...#0`), and copy-paste command patterns |
| [Troubleshooting](troubleshooting/) | Errors, limits & scaling | All 26 `UndeterminedCode` reasons and fixes, 5 non-confusion rules, all 50 SHIGURE limits (`--limit KEY=N`), common CLI diagnostics, 7 production scaling habits, and EN/JA glossary |

## Where to Start

- **New to ArchSig?** Read [Concepts & Discipline](concepts/) first, then try the 5-minute [Quick Start](../quickstart/) and browse [Bundled SKILLs](../skills/).
- **Solving a specific engineering problem?** Pick a matching playbook in [Use Cases](use-cases/), and keep [Unified DSL & I/O](dsl/) and [CLI & Query Reference](cli/) handy for exact syntax and flags.
- **Checking concurrent state transitions with TLA+ / TLC?** Go straight to [TLA+ Bridge](tla/) for integer bounds, deadlock/liveness checks, and importing TLC logs.
- **Debugging an `undetermined` verdict or CLI error?** Look up the exact code in [Troubleshooting](troubleshooting/).

## How Everything Connects

```text
External Observation (Static Analyzers / Runtime Traces / AI Agents / Engineers)
    ──> Schema (*.atoms) + Law (*.law) + ArchMap (*.archmap) + Workspace / Lock
    ── ArchSig CLI (16 commands -> Unified IR -> SHIGURE Engine) ──>
    archsig.response/1 (established / refuted / undetermined + handle + locations[] + next_actions[])
    <── Optional Two-Way Bridge: archsig tla export / ingest (TLA+ / TLC) ──>
```

For the big picture and mathematical background, see [Architecture](../architecture/), [Why ArchSig?](../why/), or switch to [SHIGURE Research (AAT)](../../aat/).
