# ArchSig 日本語マニュアル

ArchSig v0.6.1 の利用者向けマニュアルです。同梱 SKILL 群（`skills/`：専門 5 本［`archsig-test-design` 含む］・統合 `archsig-observe`・ガイド `archsig-help`・共有 `_shared`）を通じた AI エージェント運用から、統一 DSL による入力作成・全 16 CLI コマンドの実行・`archsig.response/1` 出力の読み方・13 の実践利用ケース・大規模チューニングとトラブルシューティングまでを体系的に解説します。

[English Manual](../en/README.md) | [言語選択へ戻る](../README.md)

## 目次

| 章 | ファイル | 概要 |
| --- | --- | --- |
| 1 | [概要と基本概念](01-overview.md) | ArchSig の役割、日常開発の基本から高度応用までの全体像、既存 Linter との分業、統一 DSL 入力と 3 値判定、最小核概念 6 語、対象範囲 |
| 2 | [クイックスタート](02-quickstart.md) | バンドル確認、`verify-assets.sh` 動作確認、同梱 SKILL で始める手順、基本検証から結合制約の無回帰修復まで一周する CLI デモ |
| 3 | [同梱 SKILL ガイド（専門 5 本＋統合＋ヘルプ）](03-bundled-skill.md) | 7 本の SKILL の使い分けと配置、基本 2 本＋応用 3 本の依頼テンプレート、標準 4 ステップ、ユーザーへ返される 4 つの判断関門 |
| 4 | [入出力の仕組みと読み方](04-inputs-and-outputs.md) | `archsig.workspace`・`.atoms`・`.law`・`.archmap`・`archsig.lock` の構造、重複代入・上書き保護、`archsig.response/1`・10 終了コード・`evidence.json`・`-H` 表示 |
| 5 | [実践利用ケース集](05-use-cases.md) | 第 1 段階（基本の仕様・層構造・PR 差分・競合整理）→ 第 2 段階（修復・QA・越境硬化・段階検証）→ 第 3 段階（結合修復・3 枝高次合流・将来耐性・段階移行・復元・TLA+）の全 13 シナリオ |
| 6 | [CLI コマンドリファレンス](06-cli-and-queries.md) | 全 16 コマンド、共通グローバルフラグ、ハンドル連鎖（`h_...#0`）、利用目的別の SHIGURE 自動選択ルーティング |
| 7 | [トラブルシューティング・制約・用語集](07-troubleshooting.md) | 全 26 種の判定不能理由（`UndeterminedCode`）と対処、5 つの混同禁止ルール、実践モデリング＆性能チューニング指針、全 50 項目の計算上限、日英用語対応表 |

## 目的別の読み方

- **初めて使うとき**: [第 1 章（概要）](01-overview.md) → [第 2 章（クイックスタート）](02-quickstart.md) → [第 3 章（同梱 SKILL）](03-bundled-skill.md) の順に読むと最短で運用に入れます。
- **実際の開発タスクに当てはめたいとき**: [第 5 章（実践利用ケース集）](05-use-cases.md) から近いシナリオを選び、必要に応じて [第 4 章（入出力）](04-inputs-and-outputs.md) と [第 6 章（CLI）](06-cli-and-queries.md) を参照してください。
- **`undetermined` やエラーの原因を調べたいとき**: [第 7 章（トラブルシューティング）](07-troubleshooting.md) を参照してください。
