# Math Lean Review lanes

ゲート種別に応じて独立査読の本数を分ける。いずれのモードでも、親の会話履歴・他 lane の出力・親の期待は渡さない（起動規律は共有 review protocol の「Subagent入力」）。

- **通常ゲート**: **独立 2 本**（数学 1 本 + Lean 1 本）。2 本とも承認で合格。
- **高重要度ゲート**: **独立 4 本**（数学 A/B + Lean A/B）。4 本とも承認で合格。大定理の完了判定、保護対象・Tier 1 更新、または 4 本の明示指定時に使う（A/B は主査と補助に分けず同じ基準で重複査読する）。

## Lane定義

### 数学査読（通常は 1 本 / 高重要度は A・B）

- 本文 / GOAL のtheorem claimと必要仮定を全体から読む。
- 主張の強さ、量化、係数、site / topology、反例方向、欠けた仮定、
  claim scope 外の要求混入（入力で対象外と明示された事項を含む）を独立に判定する。
- 指定された一次仕様との弱化、未解消仮定、定義不足を探す。

### Lean査読（通常は 1 本 / 高重要度は A・B）

- Lean declaration、statement、定義、型、universe、instance、仮定、proof term、
  依存補題、公理検査（専用 CI の全宣言検査がある領域は同一 head の CI 結果、それ以外は `#print axioms`）、
  placeholder scan、単一 file の focused `lake env lean` check を追う。
- 数学claimの弱化、結論相当のtheorem argument / typeclass / certificate field /
  structure fieldへの移動、未解消obligationを探す。
- material premiseのcertificate provenance、proof-use、field-contentを追う。
  explicit certificateを解消済みと即断しない。

## 追加出力

共有review protocolの出力に加え、各laneは次を返す。

1. 対象数学claimと候補Lean declaration。
2. Claim mapping。
3. Material premise分類と解消状況。
4. Certificate provenance / proof-use / field-content findings。
5. Anti-weakening verdict。
6. Axiom / dependency checksと未実行項目。

## 親の統合出力

1. 判定:
   `Reject / 証明として不十分` / `Major revisions` / `Minor issues` /
   `No major findings` / `Blocked / cannot determine`。
2. Findings。数学claim、Lean declaration、根拠、影響、必要な修正方針を含める。
3. Claim mapping。
4. Material premise audit。
5. Certificate provenance audit。
6. Proof-use / field-content audit。
7. Premise discharge status。
8. Anti-weakening verdict。
9. Undischarged obligations。
10. Axiom / dependency audit。
11. 査読別の結論と不一致。
12. 実行した検証。
13. Coverage limitsと残リスク。

`No major findings`は厳格な条件を満たした場合にのみ与える。中心claimに関わる未確認、弱化、未解消、
台帳不一致が残る場合、またはcertificate provenance / proof-use /
field-content auditが閉じていない場合は使わない。
