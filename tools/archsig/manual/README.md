# ArchSig Manual

Welcome to the ArchSig user manual. ArchSig is an AI-native architecture verification CLI powered by the **SHIGURE engine**, designed to operate with Unified DSL inputs (`archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, and auto-managed `archsig.lock`) through the bundled AI agent SKILLs (`skills/`, including `archsig-observe/` and specialized SKILLs) as well as directly from the command line across all 16 commands.

## Choose Your Language / 言語を選択

- **[English Manual](en/README.md)** — Complete user guide covering concepts, quickstart, bundled SKILL workflow, Unified DSL inputs and `archsig.response/1` outputs, 11 practical use cases, 16-command CLI reference, and troubleshooting.
- **[日本語マニュアル](ja/README.md)** — 基本概念、クイックスタート、同梱 SKILL の使い方、統一 DSL 入力と `archsig.response/1` 出力、11 の実践利用ケース、全 16 CLI コマンドリファレンス、トラブルシューティングの全体ガイド。

## Release Bundle Layout / バンドル構成

An extracted ArchSig release archive is self-contained and requires no Python runtime.
展開したリリースアーカイブは単体で完結しており、Python などの外部ランタイムは不要です。

```text
<bundle>/
├── bin/
│   └── archsig                  # Standalone CLI executable (archsig.exe on Windows)
├── skills/
│   ├── _shared/                 # Shared references, scripts/verify-assets.sh, and UC-1..UC-10 + negative DSL assets
│   ├── archsig-observe/         # Integrated all-in-one AI agent SKILL
│   ├── archsig-spec-check/      # Spec / PRD / rule compliance SKILL
│   ├── archsig-diff-check/      # PR / diff compliance and impact SKILL
│   ├── archsig-design-explore/  # Repair / design / migration exploration SKILL
│   ├── archsig-visualize/       # Architecture HTML visualization SKILL
│   └── archsig-help/            # Read-only SKILL & CLI advisor
├── manual/
│   ├── README.md                # This file
│   ├── en/                      # English manual
│   └── ja/                      # Japanese manual
├── README.md                    # Bundle overview (English)
├── README.jp.md                 # Bundle overview (Japanese)
├── WHY_ARCHSIG.md               # Positioning & comparison (English)
├── WHY_ARCHSIG.jp.md            # Positioning & comparison (Japanese)
└── LICENSE                      # License
```
