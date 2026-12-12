---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "ドキュメント概要 — ArchSig v0.6.0"
heading: "ArchSig v0.6.0 ドキュメント"
eyebrow: "DOCS // OVERVIEW"
description: "ArchSig v0.6.0 の技術マニュアル・リファレンス（基本概念、Unified DSL と入出力仕様、11 の実践ユースケース、TLA+ 双方向連携、CLI 16 コマンド、トラブルシューティング）。"
order: 260
llmsLabel: "ArchSig Docs Overview (JA)"
---

ArchSig v0.6.0 は、**SHIGURE エンジン**を搭載した単一バイナリの AI ネイティブ・アーキテクチャ検証 CLI です。ソースコードの行範囲に紐づいた観測事実と設計ルールを照合し、不足観測の最小確認計画、公開境界を保った修復案探索、複数情報源の競合トリアージ、並行 PR 合流・段階移行検証、さらに TLA+（TLC）との双方向連携を一貫して計算します。

このドキュメントハブでは、ArchSig v0.6.0 の全仕様と実践ガイドを 6 つのリファレンスに体系化しています。

## ドキュメント構成

| セクション | 対象テーマ | 内容の概要 |
| --- | --- | --- |
| [基本概念と判断規律](concepts/) | コアモデルと判定規律 | 三層分離、最小核概念 6 語、3 値判定（`established` / `refuted` / `undetermined`）、由来の 3 分離、`archsig.lock` 鮮度管理、対象範囲 |
| [Unified DSL と入出力仕様](dsl/) | 入力文法と出力契約 | `archsig.workspace`・`*.atoms`・`*.law`（全 7 プリミティブ）・`*.archmap`・`archsig.lock`、厳密数値域（`Z` / `Q` / `Fp(p)`）、`archsig.response/1`、全 10 終了コード、`-H` / `evidence.json` |
| [実践ユースケース](use-cases/) | 11 の実践プレイブック | 単一コードベースの仕様チェック・レイヤード構成から、修正案最適化、変更影響分析、競合トリアージ、並行 PR 合流、段階移行、TLA+ 連携まで |
| [TLA+ 双方向連携](tla/) | 有界モデル検査連携 | `archsig tla export` / `archsig tla ingest`、`archsig.tla-mapping/1`、対応関係の 5 区分、`proof_scope.bounded = true`、fail-closed 検証 |
| [CLI 16コマンドリファレンス](cli/) | 全コマンド・オプション | 全 16 コマンド一覧、20 の共通グローバルフラグ、自動バックエンド選択、ハンドル連鎖（`h_...#0`）、代表的な実用パターン |
| [トラブルシューティング](troubleshooting/) | 診断コードと上限一覧 | 全 26 種の判定不能理由（`UndeterminedCode`）と対処、5 つの混同禁止ルール、全 50 項目の SHIGURE 計算上限（`--limit KEY=N`）、よくあるエラーと日英用語対照表 |

## 目的別の読み順

- **初めて使うとき**: [基本概念と判断規律](concepts/) を読んだうえで、[クイックスタート](../quickstart/) と [同梱 SKILLs](../skills/) へ進むと最短で運用に入れます。
- **実際の開発タスクに当てはめたいとき**: [実践ユースケース](use-cases/) から近いシナリオを選び、必要に応じて [Unified DSL と入出力仕様](dsl/) と [CLI 16コマンドリファレンス](cli/) を参照してください。
- **条件付き状態遷移を TLA+ / TLC で検証したいとき**: [TLA+ 双方向連携](tla/) で境界指定・デッドロック検査・ログ還流の手順を確認してください。
- **`undetermined` や CLI エラーの原因を調べたいとき**: [トラブルシューティング](troubleshooting/) から該当コードを直接引けます。

## 全体構成

```text
スキーマ (*.atoms) + 設計ルール (*.law) + 観測データ (*.archmap) + Workspace / Lock
    ── ArchSig CLI (全 16 コマンド -> 統一 IR -> SHIGURE エンジン) ──>
    archsig.response/1 (established / refuted / undetermined + handle + locations[] + next_actions[])
    <── 任意の後段連携: archsig tla export / ingest (TLA+ / TLC) ──>
```

製品全体の設計思想と理論的背景は、[アーキテクチャ](../architecture/)・[Why ArchSig?](../why/)・[SHIGURE Research (AAT)](../../aat/) を参照してください。
