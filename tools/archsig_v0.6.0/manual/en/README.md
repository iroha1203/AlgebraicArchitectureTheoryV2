# ArchSig Manual (English)

This is the complete user manual for ArchSig. It guides you from core concepts and AI agent operation via the bundled SKILL (`skills/archsig-observe/`) to direct CLI usage, input/output formats, practical workflows, and troubleshooting.

[日本語マニュアル](../ja/README.md) | [Language Selection](../README.md)

## Table of Contents

| Chapter | File | Summary |
| --- | --- | --- |
| 1 | [Overview & Core Concepts](01-overview.md) | What ArchSig computes, the three core inputs and three-valued verdicts, six core terms, standalone & three-layer hub architecture, and scope boundaries |
| 2 | [Quickstart](02-quickstart.md) | Bundle verification, smoke testing, getting started via an AI agent + bundled SKILL, and running a full CLI cycle |
| 3 | [Using the Bundled SKILL (`archsig-observe`)](03-bundled-skill.md) | SKILL-first operation, four-part task framing, the standard four-step workflow, and the four human decision points |
| 4 | [Inputs, Outputs & How to Read Results](04-inputs-and-outputs.md) | Atom definitions, ArchMap, Law DSL, project manifests, output formats, exit codes, and reading saved results |
| 5 | [Practical Use Cases](05-use-cases.md) | Nine concrete playbooks from everyday spec/coding-convention checks to billing invariants, repair search, refactoring impact, static-analysis conflicts, team/PR assembly, polyglot services, TLA+ concurrency, and legacy ambiguity |
| 6 | [CLI & Query Reference](06-cli-and-queries.md) | All 11 subcommands, common options, all 38 queries grouped by six user goals, mixed execution, and handle references |
| 7 | [Troubleshooting, Boundaries & Glossary](07-troubleshooting.md) | All 21 undetermined reason codes, known boundaries, all 38 SHIGURE resource limits, common pitfalls, and the EN/JA terminology table |

## Suggested Reading Paths

- **New to ArchSig**: Start with [Chapter 1 (Overview)](01-overview.md) -> [Chapter 2 (Quickstart)](02-quickstart.md) -> [Chapter 3 (Bundled SKILL)](03-bundled-skill.md).
- **Applying ArchSig to a real engineering task**: Pick the matching scenario in [Chapter 5 (Practical Use Cases)](05-use-cases.md), then refer to [Chapter 4 (Inputs & Outputs)](04-inputs-and-outputs.md) and [Chapter 6 (CLI & Queries)](06-cli-and-queries.md) as needed.
- **Diagnosing `undetermined` results or errors**: Go straight to [Chapter 7 (Troubleshooting)](07-troubleshooting.md).
