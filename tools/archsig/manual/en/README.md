# ArchSig Manual (English)

This is the complete user manual for ArchSig v0.6.1. It guides you from core concepts and AI agent operation via the bundled SKILLs (`skills/`: 5 specialized SKILLs including `archsig-test-design`, integrated `archsig-observe`, read-only `archsig-help`, and `_shared/`) to Unified DSL inputs (`archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, `archsig.lock`), all 16 CLI commands, the `archsig.response/1` envelope, 11 practical workflows, and troubleshooting.

[日本語マニュアル](../ja/README.md) | [Language Selection](../README.md)

## Table of Contents

| Chapter | File | Summary |
| --- | --- | --- |
| 1 | [Overview & Core Concepts](01-overview.md) | What ArchSig computes, Unified DSL inputs and three-valued verdicts, six core terms, standalone & TLA+ integration, and scope boundaries |
| 2 | [Quickstart](02-quickstart.md) | Bundle verification, `verify-assets.sh` smoke testing, getting started via an AI agent + bundled SKILL, and running a full CLI cycle |
| 3 | [Using the Bundled SKILLs](03-bundled-skill.md) | Choosing and installing the 7 bundled SKILLs, four-part task framing, the standard four-step workflow, and the four human decision gates |
| 4 | [Inputs, Outputs & How to Read Results](04-inputs-and-outputs.md) | Unified DSL inputs (`archsig.workspace`, `.atoms`, `.law`, `.archmap`, `archsig.lock`), `archsig.response/1`, 10 exit codes, `evidence.json`, and `-H` human rendering |
| 5 | [Practical Use Cases](05-use-cases.md) | Eleven scenarios ordered from small to large: spec checks, layered architecture, repair optimization, failure diagnosis & future-requirement comparison, edit impact & refactoring, conflict triage, incremental checks, legacy disambiguation, polyglot services, PR merging & rollouts, and TLA+ model checking |
| 6 | [CLI Command Reference](06-cli-and-queries.md) | All 16 CLI commands, common global flags, handle chaining (`h_...#0`), and goal-driven automatic backend selection |
| 7 | [Troubleshooting, Boundaries & Glossary](07-troubleshooting.md) | All 26 `UndeterminedCode` reasons and remedies, 5 non-confusion rules, all 50 SHIGURE calculation limits, common errors, and EN/JA terminology |

## Suggested Reading Paths

- **New to ArchSig**: Start with [Chapter 1 (Overview)](01-overview.md) -> [Chapter 2 (Quickstart)](02-quickstart.md) -> [Chapter 3 (Bundled SKILL)](03-bundled-skill.md).
- **Applying ArchSig to a real engineering task**: Pick the matching scenario in [Chapter 5 (Practical Use Cases)](05-use-cases.md), then refer to [Chapter 4 (Inputs & Outputs)](04-inputs-and-outputs.md) and [Chapter 6 (CLI Reference)](06-cli-and-queries.md).
- **Diagnosing `undetermined` results or errors**: Go straight to [Chapter 7 (Troubleshooting)](07-troubleshooting.md).
