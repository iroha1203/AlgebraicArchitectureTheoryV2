# ArchSig vX.Y.Z

## Overview

ArchSig vX.Y.Z is an AI-native deterministic architecture verification and design-exploration CLI powered by the built-in **SHIGURE** algebraic and constraint solver engine.

This release adds or improves <main user-facing value>.
ArchSig computes structures, Law verification, diagnostics, repair candidates, multi-source composition, and required observations from Unified DSL inputs (`archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, and CLI-managed `archsig.lock`).

## Downloads

| Platform | Asset |
| --- | --- |
| macOS (Apple Silicon / arm64) | `archsig-vX.Y.Z-macos-arm64.tar.gz` |
| Linux x86_64 | `archsig-vX.Y.Z-linux-x86_64.tar.gz` |
| Linux arm64 | `archsig-vX.Y.Z-linux-arm64.tar.gz` |
| Windows x86_64 | `archsig-vX.Y.Z-windows-x86_64.zip` |

Use `SHA256SUMS.txt` to verify checksums.

Each archive is self-contained (no Python / Node / Java runtime required) and includes:

- `bin/archsig` (`bin/archsig.exe` on Windows)
- `skills/` (7 bundled AI agent SKILLs: 5 specialized SKILLs [`archsig-spec-check/`, `archsig-diff-check/`, `archsig-test-design/`, `archsig-design-explore/`, `archsig-visualize/`], integrated `archsig-observe/`, and read-only `archsig-help/`, plus `_shared/` references, `scripts/verify-assets.sh`, UC-1..UC-12, `profile-production-hardening/`, and negative assets)
- `manual/` (English `manual/en/` and Japanese `manual/ja/` user manuals)
- `README.md`, `README.jp.md`, `WHY_ARCHSIG.md`, `WHY_ARCHSIG.jp.md`, `LICENSE`

## Getting Started

```bash
./bin/archsig version
./bin/archsig help
```

Verify the extracted bundle assets in an isolated temporary directory:

```bash
sh skills/_shared/scripts/verify-assets.sh ./bin/archsig /tmp/archsig-verify-assets
```

Representative workflow (direct CLI or via the bundled `skills/archsig-observe/` SKILL):

```bash
./bin/archsig init --name ServiceAudit --root /path/to/repo --dir /path/to/work/ws
./bin/archsig status --workspace /path/to/work/ws/archsig.workspace --freshness
./bin/archsig verify --workspace /path/to/work/ws/archsig.workspace --snapshot v1
./bin/archsig solve --workspace /path/to/work/ws/archsig.workspace --change Rules.adjust --snapshot v1
```

## Highlights

- <User-visible change>
- <CLI / Unified DSL / SHIGURE solver / response schema change>
- <Bundled SKILL / manual / TLA+ bridge change>

## Compatibility And Migration

- Breaking change: <yes / no>
- Response envelope / semantics: `archsig.response/1` (`semantics: archsig/X.Y.Z`) <changed / unchanged>
- CLI surface: <added / changed / removed>
- Existing workflow impact: <short note>

## Verification

This release line was verified with:

- [ ] `cargo nextest run --manifest-path tools/archsig/Cargo.toml --locked` (or `cargo test --manifest-path tools/archsig/Cargo.toml --locked`)
- [ ] Bundle extraction smoke test (`./bin/archsig version` and `sh skills/_shared/scripts/verify-assets.sh`)
- [ ] Mac pre-release QA (`archsig-qa-loop`) and representative-scale benchmark
- [ ] Release asset build across all 4 targets
- [ ] `SHA256SUMS.txt` generation and verification

## Boundaries

ArchSig guarantees that its computed conclusions (`established`, `refuted`, `undetermined`, repair candidates, and `proof_scope`) follow deterministically from the supplied Atom definitions, Laws, and ArchMap observations under the stated applicability conditions.

- Fidelity of observations to real source code is tracked via `archsig.lock` freshness checks and re-observation (bundled SKILL / human review), rather than assumed by the solver alone.
- Unobserved values are never filled with zero or false; inputs outside applicability conditions, missing observations, or budget limits return typed `undetermined` results (exit `2`) with reason codes and `next_actions`.
- Model-level solutions and checks do not replace real-code verification or Lean theorem proofs.

## Related

- Release tag: `vX.Y.Z`
- Issues / PRs: #...
- User manual: `manual/README.md` (`manual/en/README.md`, `manual/ja/README.md`)
- Bundled SKILLs: `skills/archsig-observe/SKILL.md` (plus `archsig-spec-check`, `archsig-diff-check`, `archsig-test-design`, `archsig-design-explore`, `archsig-visualize`, `archsig-help`)
