# 付録A　命題から引く Lean の対応と検証手順

## A.1　対応表の読み方

本論の命題には「モデルの問題を線形写像などの数学的対象へ定式化する手順」と「定式化した対象の上で成り立つ数学的性質」の二つが含まれる。Lean で機械検証している範囲を明確にするため、以下の表では「Lean 側で前提として与えるデータ」「Lean が証明した結論」「本文の証明で担う部分」を切り分けて記す。表にない主張は本文の証明を参照されたい。ArchSig・Geth・異分野の計算の実行と数値の再現は[付録B](appendix-b-reproduction.md)で扱う。

## A.2　既存の理論との対応

[参照版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/e1b1e8d55caaef4feb706c9b1110d993062c3ea7)で宣言と仮定を照合した。ここでは既存の理論全体の再ビルドを行っていない。Lean では定理の直前ではなくファイル前半の `variable` 宣言で共通の前提（変数や型クラス制約）を置くことがあるため、リンク先では宣言の引数とそれらを合わせて確認されたい。

| 本文 | 宣言 | 一致する部分と追加条件 |
|---|---|---|
| 1.1〜1.3 | [Law.inputSet、Law.Holds](../../../../Formal/SHIGURE/Part1/Laws.lean)、[OrderedEquation.holds_iff_jointInputs_and_residual_zero](../../../../Formal/SHIGURE/Part1/RingEquations.lean) | 正の式の入力と充足。環値の等式では両辺を評価できることも要求する |
| 命題1.4・1.5 | [StructureMap.holds_map](../../../../Formal/SHIGURE/Part1/StructureMaps.lean)、[DeclarationCover.existsUnique_glue](../../../../Formal/SHIGURE/Part1/ContextGluing.lean) | 順方向の保存と、重なりで厳密に一致する宣言被覆での一意な組立て |
| 命題1.8 | [Presentation.modelAffinePointEquiv](../../../../Formal/SHIGURE/Part2/Quantities/Representation.lean) | 固定した表示での量モデルとアフィン点。双対数による展開は本文の証明による |
| 命題1.10・1.12 | [realizationQuotientEquivalence](../../../../Formal/SHIGURE/Part2/Quotient/RealizationQuotientEquivalence.lean)、[realization_isAlgebraicStack](../../../../Formal/SHIGURE/Part2/Quotient/RealizationAlgebraicStack.lean) | 固定階数の実現の商表示と代数性。1.10の開集合から表示を作る手順は本文の証明による |
| 命題1.13 | [StackQuantityProblem.fixedStructureFiber](../../../../Formal/SHIGURE/Part2/StackQuantities/RelativeGeometry.lean) | 適合する問題とアトラスを与えた上でのファイバーの比較。表示の構成と降下は本文の証明による |
| 命題1.14・1.15 | [decision_sufficient_iff、numerical_sufficient_iff](../../../../research/lean/ResearchLean/AG/RepairObservationDuality/FiberSufficiency.lean) | 固定した補正方程式の可否・補正値。一般の集合上の共通選択は本文の証明による |
| 定理4.4 | [repair_nonempty_iff_obstruction_zero、h0Equiv](../../../../research/lean/ResearchLean/AG/RelativeRepairComposition/RelativeComplex.lean)、[repairOrbitAddTorsor、autH0Equiv](../../../../research/lean/ResearchLean/AG/RelativeRepairComposition/SupportedClassification.lean) | 面と関係式の整合性を与える。許可範囲内の解の軌道をトーサーとして扱うときは解の存在を仮定する |
| 定理4.7 | [repair_nonempty_iff_hits](../../../../research/lean/ResearchLean/AG/RelativeRepairComposition/OriginalRangeClassification.lean) | 元の変更範囲に対する修復の存在と、不能証拠の支持をすべて横切る条件 |

## A.3　この論文のために検証した部分

各ファイルの名前空間は `ArchSigPaper` の下にファイル名を付けたもの。ただし Amounts だけは `ArchSigPaper` 直下である。表の複数の行にまたがる定理を続けて使う際は、前の結論が次の仮定を満たすことを本文で確認している。

| 本文 | ファイルと宣言 | 仮定と結論 |
|---|---|---|
| 定理4.4 | [Measurements](../related-work/Measurements.lean) の `repair_exists_iff`、`repairClass_surjective`、`repairClass_eq_iff`、`translate_repair`、`stabilizer` | 範囲を固定し、合成が零の線形写像を与える。余核による存在判定、基準解を選んだときの商への全射と同値判定、再同定による解の保存と安定化群。経路からの写像の構成と亜群の記述は本文の証明による |
| 定理4.7・命題4.9 | [Images](../related-work/Images.lean) の `mem_iff_correction`、`mem_iff_transversal`、`minimal_iff_feasible`、`all_feasible_iff_ranges` | 有限な許可範囲（`M : Finset E`）と消去後の候補の線形写像から出発。像への所属、補正、双対条件を比較。二つの要求での極小範囲族の一致と全範囲の可否の一致、全要求の可否と個々の像の関係 |
| 命題4.9に続くより強い主張への反例 | 同じファイルの `diagonal`、`changes_after_rotation`、`changes_after_scaling` | 有理数上の三候補。要求を替えると可否が変わる例と、可否がすべて同じでも補正値が変わる例 |
| 定理4.10・4.11 | [Measurements](../related-work/Measurements.lean) の `decides_iff`、`fixes_iff`、`rank_bound`、`dimension_identity` | 可解な点を原点に移した線形問題で、固定観測の核による判定と階数下界。有限次元での制限前後の次元恒等式。適応的な質問の下界は本文の証明による |
| 命題6.1 | [Amounts](../related-work/Amounts.lean) の `nearest_spec`、`delta_iff`、`list_nearest` | 三つの独立な二値スイッチ、等しい反転費用。最も近い（最小費用の）正常配置、回数対と符号付き編集、一覧への拡張 |
| 定理6.2 | 同じファイルの `detects_iff`、`decidesCount_iff`、`detection_bound`、`count_bound`、`binary`、`ternary`、`detects_pair`、`count_pair`、`count_iff_paths`、`count_iff_edits` | 非負整数額、一回の加法観測。検出・件数と単射性、総額の下限と達成。二経路に移し、件数と編集を比較 |
| 補題6.3 | [UniqueWeights](../related-work/UniqueWeights.lean) の `unique_weights` | 底が2以上、全桁列で単射、容量の等号を仮定。並べ替えを除いた重みの一意性 |
| 系6.4・定理6.5・命題6.6 | [Blocks](../related-work/Blocks.lean) の `seven`、`capacity`、`exclusive`、`shared_three` | 全桁列での単射を仮定した七進の下限と複数回の容量上限。三値で等号なら各列がちょうど一行で正。三項目を二回で区別する具体例の単射性。配置から桁列への帰着、等号の逆向きと最適性は本文の証明による |
| 定理8.2 | [GroupReadout](../related-work/GroupReadout.lean) の `count_iff_sites`、`count_iff_evenRelations`、`fiber_injective`、`injective_of_noTwoTorsion`、`torsion_bound`、`binary_bound` | 固定した可換群値の加法観測、全三値列。件数・位置・偶数関係の同値、同じ読みの候補から二倍で消える部分群への単射と個数の上限。定理8.5の等号分類は本文の証明による |

## A.4　検証を繰り返す

2026年12月13日、リポジトリの [Lean 4.28.0](../../../../lean-toolchain) と[固定した依存関係](../../../../lake-manifest.json)を使用した。依存関係のビルド済み環境で、リポジトリのルートから次のコマンドを一行ずつ実行する。前の処理が正常に終了したことを確認してから次に進む。

```sh
lake env lean outreach/paper/shigure/related-work/Amounts.lean
lake env lean outreach/paper/shigure/related-work/Images.lean
lake env lean outreach/paper/shigure/related-work/Measurements.lean
lake env lean outreach/paper/shigure/related-work/UniqueWeights.lean
lake env lean outreach/paper/shigure/related-work/Blocks.lean
lake env lean outreach/paper/shigure/related-work/GroupReadout.lean
```

六ファイルの検証はすべて通った。末尾の `#print axioms` で調べた40宣言の公理依存は Lean の標準公理（`propext`、`Classical.choice`、`Quot.sound`）の範囲内に収まっており、未証明の仮定（`sorry`）や独自の公理は含まれない。これらの宣言には、ArchSig の実装、観測記録の正しさ、Geth への翻訳の検証は含まれない。

検証時の SHA-256 は次のとおりである。論文ディレクトリから `shasum -a 256 related-work/*.lean` で比較できる。

```text
68df03c271ea7994de5526efef903697ac9190db6a389eceb7a8b0f04a340166  related-work/Amounts.lean
b0c6545dff570bf789ef13c00b64d04a0192e8f20b0db7472d25ad964fc81322  related-work/Blocks.lean
250c7233f10db844c095b9f775a89dbb5903b5f567dcf302b9ba02573247433e  related-work/GroupReadout.lean
16ae26264537fadd79349bc4d21e512b574bcd019c527eb818b2059056f136bf  related-work/Images.lean
0932c49b028489eaa6c915f294ee18bc8ebbb2ab3c936d2c7933db3b0a12a330  related-work/Measurements.lean
c0e40a35cd4e989735a73a484bf567363ac7434c63f92df0434f0a3ef578a1c0  related-work/UniqueWeights.lean
```
