# 第 6 章: CLI コマンドリファレンス（全 16 コマンド）

[← 第 5 章: 実践利用ケース集](05-use-cases.md) | [目次へ戻る](README.md) | [第 7 章: トラブルシューティングへ進む →](07-troubleshooting.md)

## 1. 全 16 コマンド一覧

すべてのコマンドは `--flag value` と `--flag=value` の両形式を受理します。詳細は `archsig help <COMMAND>` でも取得できます。

| カテゴリ | コマンド | 用途と構文 |
| --- | --- | --- |
| 準備・保守 | `init` | 新規ワークスペース生成: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL 正規フォーマット・検査: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | ロック更新・検査・安全追従・明示再ハッシュ: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | `.archmap` と `archsig.lock` の排他型安全更新: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| 準備・保守 | `status` | 入力一括静的検査・宣言一覧・欠測一覧・鮮度照合: `archsig status [--freshness]` |
| 中核計算 | `verify` | 設計ルール検証（既定 1 invariant あたり上限 50 件まで違反列挙）・値評価・部分評価・全語安全・閉部分不能証明: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval V \| --on H \| --all-words \| --closed-scope]` |
| 中核計算 | `solve` | 修復案・最小範囲・パレート・障害診断・将来要求耐性・却下理由照会: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| 中核計算 | `compose` | 分担統合・並行合流・公開境界補完・内部置換・段階移行・解像度比較: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| 中核計算 | `triage` | 複数情報源競合トリアージ・別名文脈同値性: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| 中核計算 | `plan-obs` | 未決ハンドル欠測追跡・複数解釈・最小線形実現・対応表十分性: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| 中核計算 | `diff` | 影響範囲算出・スナップショット／候補間比較: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドル・候補割当て・`evidence.json` 抽出: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `explain` | 判定根拠（観測事実・適用範囲・バックエンド/証明証跡・`ir_sync`）のオフライン照会: `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]`（`-H` で 4 セクション表示） |
| 照会・連携 | `tla` (`export` / `ingest`) | TLA+/`.cfg`/`tla-mapping.json` 導出と TLC ログ還流: `archsig tla export ...` / `archsig tla ingest ...` |
| 情報 | `version` | バージョン・出力形式・仕様識別子返却: `archsig version` |
| 情報 | `help` | コマンド一覧と共通フラグ返却: `archsig help [COMMAND]` |

---

## 2. 共通グローバルフラグ

| フラグ | 説明 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` パス明示 | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードルートの上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイル（反復・CSV 可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイル（反復・CSV 可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイル（反復・CSV 可） | `workspace.maps` |
| `--locked` | `archsig.lock` 書換禁止・鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイル鮮度照合省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | コマンド単位キャッシュを使用せず全再計算 | 無効 |
| `-H`, `--human` | 人間向け整形出力（`--format human` と同義） | `json` |
| `--format json\|pretty\|human` | 標準出力形式（既定 1 行正規 JSON） | `json` |
| `--full-evidence` | `evidence.json` 全量を標準出力へ展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限上書き（反復可） | `workspace` / 既定値 |
| `--timeout DURATION` | 協調タイムアウト（`500ms`, `30s`, `2m`, `1h`）→ exit `124` | 無制限 |
| `--jobs N` | 決定論的並列ワーカー数（`--jobs 1` とバイト同一） | `1` |
| `--max-file-bytes N` | 読込ファイル最大サイズ（バイト） | `67108864`（64 MiB） |
| `--out DIR` | 出力ディレクトリ（`response.json`, `evidence.json`, TLA+） | `.archsig/` のみ |
| `--overwrite` | 既存 `--out DIR` 上書き許可（symlink は常に拒否） | 無効 |
| `--create-parents` | `--out DIR` 等の不足親ディレクトリ作成 | 無効 |
| `--no-fsync` | 保存時 `fsync` 省略（高速テスト用） | 無効 |
| `--verbose` / `--progress` | 進捗とバックエンド情報を stderr へ出力 | 無効 |

---

## 3. 利用目的別の自動バックエンド選択とハンドル連鎖

利用者がバックエンド名を指定する必要はありません。統一 IR の構造とフラグに応じてコンパイラが最適バックエンドを自動選択し、`handle`（例: `h_sol_7f3a`）を返します。

- **ハンドル連鎖例**:
  - `verify`（`undetermined`）→ `plan-obs --from h_ver_...`
  - `solve` → `show h_sol_...#0 --evidence` → `verify --on h_sol_...#0`
  - `solve`×2（または 3+）→ `compose --merge h_a#0 h_b#0`
  - `solve` → `diff v1 --on h_sol_...#0` / `tla export --on h_sol_...#0`
- **スナップショット束縛と開領域全称**: `--bind param=@snapshot/subject` で特定個体に束縛でき、未束縛のエンティティ引数は対象スナップショット内の適合個体すべてに展開されます。`forall x: E` のような型全体全称を含むルールを確定するには `.archmap` に `complete E`（`archsig record --complete ... [--where field==subj]`）を記録します。未記録時は `undetermined`（`unobserved_dependency`）となり、反例発見時は `refuted` が保存されます。
- **未観測スロット下での 4 階層判定と移行経路検証**: `solve` / `plan-obs` は有限な未観測組み合わせ全体で解の存在・一意性・共通修復候補有無と最小追加観測セットを算出します。`compose --migrate` は等費用の代替最適経路と、フェーズ条件付き移行における直接切替違反（drain 等を経ない即座の切替禁止）を検証します。
- **`--jobs N` の決定論性**: `--jobs 1` と `--jobs 4` は出力順序・JSON・SHA-256 ともにバイト完全一致します。
