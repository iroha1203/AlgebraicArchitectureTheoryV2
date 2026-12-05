# ArchSig Manual

Welcome to the ArchSig user manual. ArchSig is an architecture verification CLI with the built-in algebraic and constraint solver engine **SHIGURE**, designed to work through the bundled AI agent SKILL (`skills/archsig-observe/`) as well as directly from the command line.

## Choose Your Language / 言語を選択

- **[English Manual](en/README.md)** — Complete user guide covering concepts, quickstart, bundled SKILL workflow, inputs/outputs, practical use cases, CLI/query reference, and troubleshooting.
- **[日本語マニュアル](ja/README.md)** — 基本概念、クイックスタート、同梱 SKILL の使い方、入出力の読み方、実践利用ケース、CLI・問いリファレンス、トラブルシューティングの全体ガイド。

## Release Bundle Layout / バンドル構成

An extracted ArchSig release archive is self-contained and requires no Python runtime.
展開したリリースアーカイブは単体で完結しており、Python などの外部ランタイムは不要です。

```text
<bundle>/
├── bin/
│   └── archsig                  # Standalone CLI executable (archsig.exe on Windows)
├── skills/
│   └── archsig-observe/         # Bundled AI agent SKILL, references, scripts, and sample assets
├── manual/
│   ├── README.md                # This file
│   ├── en/                      # English manual
│   └── ja/                      # Japanese manual
├── README.md                    # Bundle overview
└── LICENSE                      # License
```
