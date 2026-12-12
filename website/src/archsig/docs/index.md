---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Docs Overview — ArchSig v0.6.0"
heading: "ArchSig v0.6.0 Documentation"
eyebrow: "DOCS // OVERVIEW"
description: "Complete technical manual and reference for ArchSig v0.6.0: core concepts, Unified DSL & I/O, 11 practical use cases, TLA+ bridge, all 16 CLI commands, and troubleshooting."
order: 210
llmsLabel: "ArchSig Docs Overview (EN)"
---

ArchSig v0.6.0 is a single-binary, AI-native architecture verification CLI powered by the **SHIGURE engine**. It checks design rules against source-anchored code observations, plans minimal follow-up reads when data is missing, searches valid repairs under fixed boundaries, triages conflicting sources, composes multi-team models and concurrent PRs, and bridges guarded state transitions to TLA+ (TLC).

This documentation hub covers the complete specification and operational manual for ArchSig v0.6.0.

## Documentation Map

| Section | Focus | What You Will Find |
| --- | --- | --- |
| [Concepts & Discipline](concepts/) | Core model & verdict rules | Three-layer separation, the six core terms, three-valued verdicts (`established` / `refuted` / `undetermined`), provenance separation, `archsig.lock` SSOT, and scope boundaries |
| [Unified DSL & I/O](dsl/) | Input & output contracts | `archsig.workspace`, `*.atoms`, `*.law` (all 7 primitives), `*.archmap`, `archsig.lock`, exact numeric domains (`Z`, `Q`, `Fp(p)`), `archsig.response/1`, all 10 exit codes, and `-H` / `evidence.json` |
| [Use Cases](use-cases/) | 11 practical playbooks | End-to-end engineering scenarios from single-codebase spec checks and layered architecture to repair optimization, multi-PR merging, staged rollouts, and TLA+ model checking |
| [TLA+ Bridge](tla/) | Bounded model checking | Bidirectional `archsig tla export` and `archsig tla ingest`, `archsig.tla-mapping/1`, five correspondence kinds, `proof_scope.bounded = true`, and fail-closed guarantees |
| [CLI & Query Reference](cli/) | Complete command reference | All 16 CLI commands, 20 global flags, automatic backend routing, handle chaining (`h_...#0`), and practical command patterns |
| [Troubleshooting](troubleshooting/) | Diagnostics & limits | All 26 `UndeterminedCode` reasons and remedies, five non-confusion rules, all 50 SHIGURE calculation limits (`--limit KEY=N`), common errors, and EN/JA glossary |

## Suggested Reading Paths

- **New to ArchSig**: Start with [Concepts & Discipline](concepts/), then follow the hands-on [Quick Start](../quickstart/) and [Bundled SKILLs](../skills/) guides.
- **Applying ArchSig to an engineering task**: Pick the matching playbook in [Use Cases](use-cases/), and refer to [Unified DSL & I/O](dsl/) and [CLI & Query Reference](cli/) for exact syntax and flags.
- **Connecting guarded transitions to TLA+ / TLC**: Go directly to [TLA+ Bridge](tla/) for export bounds, deadlock checks, and counterexample ingestion.
- **Diagnosing `undetermined` verdicts or CLI errors**: Look up the exact reason code or error in [Troubleshooting](troubleshooting/).

## Architecture at a Glance

```text
Schema (*.atoms) + Law (*.law) + ArchMap (*.archmap) + Workspace / Lock
    ── ArchSig CLI (16 commands -> Unified IR -> SHIGURE Engine) ──>
    archsig.response/1 (established / refuted / undetermined + handle + locations[] + next_actions[])
    <── Optional Bidirectional Bridge: archsig tla export / ingest (TLA+ / TLC) ──>
```

For the product overview and mathematical foundations, see [Architecture](../architecture/), [Why ArchSig?](../why/), or switch to [SHIGURE Research (AAT)](../../aat/).
