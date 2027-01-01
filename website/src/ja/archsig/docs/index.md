---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "ドキュメント概要 — ArchSig v0.6.1"
heading: "ArchSig v0.6.1 ドキュメント"
eyebrow: "DOCS // OVERVIEW"
description: "ArchSig v0.6.1 の技術マニュアル・リファレンス（基本概念、Unified DSL と入出力仕様、13 の実践ユースケース、6 区分 TLA+ 双方向連携、CLI 16 コマンド、トラブルシューティング）。"
order: 260
llmsLabel: "ArchSig Docs Overview (JA)"
---

> **このページでわかること**: ArchSig v0.6.1 の 6 つの技術ドキュメントがそれぞれ何を扱っているか、全体像をひと目で把握できます。今の目的に合わせて、最初に読むべきページを選べます。

ArchSig v0.6.1 は、**SHIGURE エンジン**を搭載した単体バイナリの Rust 製 CLI です。静的解析・実行ログ・AI エージェント・人間が `.archmap` に記録した行番号つきの観測事実と設計ルール（Law）を照合し、仕様・セキュリティ基準チェック、Law 駆動 QA テスト設計、不足している観測の確認計画、最小・一括修正案の計算、複数観測者の食い違い収束、並行 PR の合流チェック、必要に応じた TLA+（TLC）連携までを一貫して計算します。

## ドキュメント一覧

| セクション | テーマ | 書いてあること |
| --- | --- | --- |
| [基本概念と判断規律](concepts/) | コアの考え方と判定ルール | 3 層構造、基本用語 6 つ、3 値判定（`established` / `refuted` / `undetermined`）、情報源の区別、`archsig.lock` の役割、対応範囲 |
| [Unified DSL と入出力仕様](dsl/) | ファイル書式と出力仕様 | `archsig.workspace`・`*.atoms`・`*.law`（全 7 プリミティブ）・`*.archmap`・`archsig.lock`、厳密数値型（`Z` / `Q` / `Fp(p)`）、`archsig.response/1`、全 10 終了コード、`-H` / `evidence.json` |
| [実践ユースケース](use-cases/) | 13 の実践手順 | 日常の仕様チェック・層構造・PR 差分から、Law 駆動 QA・本番セキュリティ監査・結合修復・3 枝並行 PR 合流・段階移行・TLA+ 連携までの 3 段階シナリオ |
| [TLA+ 双方向連携](tla/) | モデル検査との連携 | `archsig tla export` / `archsig tla ingest`、`archsig.tla-mapping/1`、対応関係の 6 区分（活性・境界超過診断含む）、`proof_scope.bounded = true`、安全停止ルール |
| [CLI 16コマンドリファレンス](cli/) | 全コマンドとオプション | 全 16 コマンド一覧、20 の共通グローバルフラグ、ソルバ自動選択、ハンドル連携（`h_...#0`）、すぐ使えるコマンド例 |
| [トラブルシューティング](troubleshooting/) | エラー・上限・実運用指針 | 全 26 種の判定不能理由（`UndeterminedCode`）と対処法、5 つの混同禁止ルール、全 50 項目の計算上限（`--limit KEY=N`）、よくあるエラー、実運用スケーリング 7 箇条、日英用語表 |

## 目的に合わせた読み進め方

- **初めて触るとき**: まず [基本概念と判断規律](concepts/) を読み、続けて 5 分で動かせる [クイックスタート](../quickstart/) と [同梱 SKILLs](../skills/) へ進むのが最短です。
- **目の前の開発課題に使いたいとき**: [実践ユースケース](use-cases/) から近いシナリオを選び、文法やフラグの確認に [Unified DSL と入出力仕様](dsl/) と [CLI 16コマンドリファレンス](cli/) を引いてください。
- **条件付きの状態遷移を TLA+ / TLC で検証したいとき**: [TLA+ 双方向連携](tla/) で範囲指定・デッドロック／活性検査・ログ取り込みの手順を確認できます。
- **`undetermined` や CLI エラーが出たとき**: [トラブルシューティング](troubleshooting/) で該当コードの原因と対処法をそのまま引けます。

## 全体の流れ

```text
外部の観測（静的解析 / 実行ログ / AI エージェント / 人間）
    ──> スキーマ (*.atoms) + 設計ルール (*.law) + 観測データ (*.archmap) + Workspace / Lock
    ── ArchSig CLI (全 16 コマンド -> 統一 IR -> SHIGURE エンジン) ──>
    archsig.response/1 (established / refuted / undetermined + handle + locations[] + next_actions[])
    <── 任意の双方向連携: archsig tla export / ingest (TLA+ / TLC) ──>
```

製品全体の狙いや数学的な背景については、[アーキテクチャ](../architecture/)・[Why ArchSig?](../why/)・[SHIGURE Research (AAT)](../../aat/) をご覧ください。
