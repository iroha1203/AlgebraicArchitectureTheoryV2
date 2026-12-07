# ArchSig Manual

Welcome to the ArchSig user manual. ArchSig is an AI-native architecture verification CLI with the built-in algebraic and constraint solver engine **SHIGURE**, designed to operate with Unified DSL inputs (`archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, and auto-managed `archsig.lock`) through the bundled AI agent SKILL (`skills/archsig-observe/`) as well as directly from the command line across all 15 commands.

## Choose Your Language / 言語を選択

- **[English Manual](en/README.md)** — Complete user guide covering concepts, quickstart, bundled SKILL workflow, Unified DSL inputs and `archsig.response/1` outputs, 9 practical use cases, 15-command CLI reference, and troubleshooting.
- **[日本語マニュアル](ja/README.md)** — 基本概念、クイックスタート、同梱 SKILL の使い方、統一 DSL 入力と `archsig.response/1` 出力、9 つの実践利用ケース、全 15 CLI コマンドリファレンス、トラブルシューティングの全体ガイド。

## Release Bundle Layout / バンドル構成

An extracted ArchSig release archive is self-contained and requires no Python runtime.
展開したリリースアーカイブは単体で完結しており、Python などの外部ランタイムは不要です。

```text
<bundle>/
├── bin/
│   └── archsig                  # Standalone CLI executable (archsig.exe on Windows)
├── skills/
│   └── archsig-observe/         # Bundled AI agent SKILL, references, verify-assets.sh, and UC-1..UC-9 DSL assets
├── manual/
│   ├── README.md                # This file
│   ├── en/                      # English manual
│   └── ja/                      # Japanese manual
├── README.md                    # Bundle overview
└── LICENSE                      # License
```
