# 観測規律と実践手順

## 1. コードの使用文脈を読む基準

設計対象を読む際は、識別子名の一致だけでまとめず、次の 3 点を一単位として把握する。

1. **操作（`operation`）**: 事前条件（`when` ガード）・状態更新（`x.f'`）・正常終了／例外／無作用の出口。
2. **共有状態（`entity` / `expose`）**: 初期値・所有関係（`owned by`）・外部から読み取れる公開値と変更経路。
3. **設計ルール（`invariant`）**: ルールの根拠（仕様文書 / 設計規約 / 実装のふるまい）、適用前提 `when`、例外対象。

- テストコード、生成物、一時実行ログは `observed` 区分へ混ぜない。
- 名前が似ていても使用文脈が異なる対象を無理に同一視せず、別名疑いがある段階では `candidate alias a == b` として記録し、`archsig triage --aliases` で文脈同値性を判定する。

---

## 2. `archsig lock` による鮮度保証ライフサイクル

`archsig.lock` には、語彙の canonical digest と、各 `@ "rel/path:L1-L2"` アンカーの 0-based UTF-8 バイト区間 `byte_span`・抜粋ハッシュ `excerpt_digest` が記録される。

| 状態 | `status --freshness` の分類 | 推奨される次操作 |
| --- | --- | --- |
| 実ファイル内容も位置も一致 | `fresh` | そのまま `--locked` で厳密検証可能 |
| 上の行編集等で行番号だけがずれた（同一抜粋がファイル内に 1 箇所だけ存在） | `line_shifted` | `archsig lock --relocate`（`.archmap` 行範囲と `archsig.lock` を原子的追従更新） |
| 参照箇所の中身自体が書き換わった（または同一抜粋が複数箇所） | `stale_content` | `archsig diff --impact` で影響範囲を確認し、変更後を再観測したうえで人間確認後に `archsig lock --rehash [--anchor "path:L1-L2"]` |
| 参照先ファイルが存在しない | `missing_file` | ファイルパスを修正するか該当対象を `record --remove` 等で更新 |

重要規律:
- **無断上書き禁止**: 既定の `archsig lock` や `archsig record` は、既存アンカーに 1 件でも不一致があると `excerpt_digest` を上書きせず停止する。
- **CI 等での厳格固定**: `--locked` を付けて計算コマンドを実行すると、1 バイトの鮮度ずれや未ロック項目も `lock_stale`（exit `65`）で拒否される。

---

## 3. 変更影響分析（`diff --impact`）と変更前後比較（`diff s1 s2`）

- **精密な影響範囲算出**: `archsig diff --impact`（または `--changed PATH`）は、統一 IR の双方向依存グラフ上で変更ファイルの影響を受けるスナップショット・Law 宣言だけを抽出する（無関係な宣言を不当に巻き込まない）。
- **変更前後比較と SNF 再利用**: 変更後の再観測は同一スナップショットを上書きせず、`archsig record --snapshot v2 --extends v1 ...` で新スナップショットとして記録し、`archsig diff v1 v2 [--snf-reuse]` で判定の改善・退行・差分スロット・作用素不変時の SNF 再利用結果を確認する。

---

## 4. 観測十分性検査と 5 つの混同禁止規律

- **観測項目による判定分割の有無確認**: `archsig plan-obs --check-fibers --expose <Law.Expose> --target <Law.Invariant>` により、指定した公開観測値が同じなのにルール判定が分かれる反例対がないか検査できる。
- **5 つの混同禁止規律**:
  1. **未観測（`missing`）≠ `0` / `false` / `[]` / `none`**
  2. **モデル上の候補解存在 ≠ `Q` 点 / `Z` 点の実在**（非線形多項式は `nonlinear_point_existence_out_of_scope` を返す）
  3. **複数解あり ≠ 解なし（`refuted`）**（複数候補は `established`＋候補一覧 `h#0, h#1, ...`）
  4. **空ファイバー（整合分岐 0 件）≠ 全解釈成立**（`undetermined`, `empty_interpretation_fiber`, `vacuously_true_empty_fiber: true`）
  5. **モデル上の検算（`exact_algebraic_model` / `bounded_model_check`）≠ 実コード動作証明**
