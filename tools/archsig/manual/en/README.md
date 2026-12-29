# ArchSig Manual (English)

This is the complete user manual for ArchSig v0.6.1. It guides you from core concepts and AI agent operation via the bundled SKILLs (`skills/`: 5 specialized SKILLs including `archsig-test-design`, integrated `archsig-observe`, read-only `archsig-help`, and `_shared/`) to Unified DSL inputs (`archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, `archsig.lock`), all 16 CLI commands, the `archsig.response/1` envelope, 13 practical workflows, and production tuning & troubleshooting.

[日本語マニュアル](../ja/README.md) | [Language Selection](../README.md)

## Table of Contents

| Chapter | File | Summary |
| --- | --- | --- |
| 1 | [Overview & Core Concepts](01-overview.md) | What ArchSig computes, full-lifecycle coverage from everyday basics to advanced computation, Unified DSL inputs and three-valued verdicts, six core terms, and scope boundaries |
| 2 | [Quickstart](02-quickstart.md) | Bundle verification, `verify-assets.sh` smoke testing, getting started via an AI agent + bundled SKILL, and a CLI walkthrough from basic `verify`/`diff` to coupled repair |
| 3 | [Using the Bundled SKILLs](03-bundled-skill.md) | Choosing and installing the 7 bundled SKILLs, 5 progressive prompt templates (2 basic + 3 advanced), four-part task framing, the standard four-step workflow, and the four human decision gates |
| 4 | [Inputs, Outputs & How to Read Results](04-inputs-and-outputs.md) | Unified DSL inputs (`archsig.workspace`, `.atoms`, `.law`, `.archmap`, `archsig.lock`), duplication/provenance guards, `archsig.response/1`, 10 exit codes, `evidence.json`, and `-H` human rendering |
| 5 | [Practical Use Cases](05-use-cases.md) | Thirteen scenarios across three stages: everyday basics (specs, layers, PR diffs, triage), repair/QA/cross-domain/incremental checks, and advanced computation (coupled repair, 3-branch merge, future resilience, staged rollouts, trace restoration, TLA+) |
| 6 | [CLI Command Reference](06-cli-and-queries.md) | All 16 CLI commands, common global flags, handle chaining (`h_...#0`), and goal-driven automatic backend selection |
| 7 | [Troubleshooting, Boundaries & Glossary](07-troubleshooting.md) | All 26 `UndeterminedCode` reasons and remedies, 5 non-confusion rules, production modeling & scaling tips, all 50 SHIGURE calculation limits, common errors, and EN/JA terminology |

## Suggested Reading Paths

- **New to ArchSig**: Start with [Chapter 1 (Overview)](01-overview.md) -> [Chapter 2 (Quickstart)](02-quickstart.md) -> [Chapter 3 (Bundled SKILL)](03-bundled-skill.md).
- **Applying ArchSig to a real engineering task**: Pick the matching scenario in [Chapter 5 (Practical Use Cases)](05-use-cases.md), then refer to [Chapter 4 (Inputs & Outputs)](04-inputs-and-outputs.md) and [Chapter 6 (CLI Reference)](06-cli-and-queries.md).
- **Diagnosing `undetermined` results or errors**: Go straight to [Chapter 7 (Troubleshooting)](07-troubleshooting.md).
