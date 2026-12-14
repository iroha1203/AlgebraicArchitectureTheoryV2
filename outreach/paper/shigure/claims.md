# SHIGURE の主張と証拠の対応

以下は検証する問いと必要な証拠の設計である。原稿への採用時に、主張ごとに対象、仮定、結論、
参照先の固定版、該当箇所、確認者、確認日を記録する。

| 対象 | 確かめる問い | 必要な一次証拠 |
|---|---|---|
| 観測と必要情報 | 同じ観測を持つ実現で判断が一致するか | [第20章](../../../docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md)の定理20.4、[第21章](../../../docs/aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)の判定と数値補正の条件、事例の観測対 |
| アリアドネの分類 | 固定部分があるとき、何が修復の存在と自由度を決めるか | [第11章](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)の定理11.5と紙上の証明。実際の操作と補正座標の対応 |
| 局所合成と双対分類 | 局所表現から何を復元でき、どの変更範囲が極小か | 同章の定理11.7・11.8の仮定、証明、[局所消去と双対探索](../../../tools/archsig/crates/shigure/src/algebra/ariadne.rs)、独立列挙との比較 |
| 修復から将来要求へ | 修復点で指定した要求の変化を一次まで持ち上げられるか | [第12章](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md)の命題12.20。[二経路の例](plan.md#修復から将来要求へ)の基点、要求方向、許可した係数、出金額による場合分け、判定が変わる反例 |
| Lean との対応 | 紙上のどの部分と同じ対象・仮定・結論を持つか | [ResearchLean の対応候補](../../../research/lean/ResearchLean/AG/RelativeRepairComposition/OriginalRangeClassification.lean)の宣言、固定版と検証記録。ソースの存在とカーネル検査を区別する |
| 実装上の判断 | 意図した計算経路が実際に使われたか | [適用条件](../../../docs/tool/archsig_v0_6_0_io/computations.md)、実行入力、応答、証跡、独立検算 |
| 問いをまたぐ再利用 | 以前の判定・補正値・修正式をどの条件で引き継げるか | [実験計画](experiment.md)の項目別記録、提供元と利用先、用途、条件を変えたときの一致例と反例 |
| ひとつの幾何の適用範囲 | 九つの問いの間でどんな対応を構成でき、どの判断を保てるか | [論文設計](plan.md#ひとつの幾何の上で九つの問いをつなぐ)の各接続について、対象と写像、保存条件の証明または反例、追加した入力、回答区分、計算上限、未実施の理由 |
| 局所計算の効果 | 全体と同じ判断を保てるか。再計算量と実行性能はどう変わるか | 局所消去と全体求解、影響範囲に基づく再検査と全件再検査の各比較。判定、読取り箇所、再計算量、キャッシュ条件、実行時間、最大メモリ使用量 |
| OSS の動作 | 変更後の実装が要求を満たし、移行中にも必要な性質を保ったか | 上流の固定版、差分、段階ごとのテスト出力、再観測した ArchMap と全件再検査 |

## 追加の証明と対照実験

[第2章の図1](ja/02-archsig.md)に示す二経路で、同じ最終残高が何を保証するかを出発点にする。以下は2026年12月13日に OpenAI Codex が照合した追加分である。再現時にはこの表と同じ版のファイルを使う。[付録A](ja/appendix-a-lean-correspondence.md)で宣言の仮定を、[付録B](ja/appendix-b-reproduction.md)で計算条件・実行版・測定の単位を確認できる。

| 本文 | 成立条件と結論 | 確認した証拠と限界 |
|---|---|---|
| 命題1.8、3.2、3.6 | 係数の特殊化や許可範囲を固定する順序で、必要な区別が変わる | [第1章](ja/01-foundations.md)の残差イデアルの像と[第3章](ja/03-diagnosis.md)の出金0、八配置と八範囲。編集の指定方法ごとに比較 |
| [命題4.9、定理4.10・4.11](ja/04-ariadne.md) | 全要求の可否を保つのに必要十分な各候補の像は、具体的な補正を決めるには足りない | [三候補の反例](related-work/Images.lean)と[一次計算](geth/directions/README.md)。新旧62条件で496判定。固定した観測の階数と実装の費用を区別 |
| 系5.4、7.3 | 三変更の混合差分。全ての二変更での合格は一般には不十分 | [公開情報、合成、移行の137試行](geth/composition/README.md)。三者の代数的反例と[実際の二親マージ三件](geth/transitions/README.md)を分ける |
| 5.3、7.3 | 倍率を替えた要求と元の要求では合否が異なる。版と時刻が異なると実行前に拒否される場合がある | [倍率、旧新版、Hive 由来の対照](geth/transitions/README.md)。[共通48条件](geth/directions/compare_reach.py)では二値の到達先集合まで一致。外部の Hive 全体の試験は含まない |
| 7.5、表5・4 | 同じ判定でも時間の短縮は条件に依存する | [局所消去](geth/elimination/README.md)では変更後に末端の再計算を減らしても遅くなった。[影響範囲](geth/impact/README.md)で選択した部分の再検査は全件と224件一致。範囲から V を故意に外した例で失敗 |
| 命題6.6・6.7、8.6 | 三項目二回の最小上限は3 Gwei。入口を追加すると二進の額で配置を読める | [単射の具体例](related-work/Blocks.lean)、[入口と追試](geth/probes/README.md)の二項目全64配置と16項目72配置を分ける。直接の最適化の未決は[付録B](ja/appendix-b-reproduction.md) |
| 定理8.5、命題8.8 | 固定した有限可換群での表示数と等号条件。次元上限のある線形実現の同定 | [四ボタンまでの列挙](applications/replay/designs.py)、[短い取引列からの復元](geth/fibers/README.md)。復元に使わなかった長さ4の48件で残高が一致 |
| 9.5〜9.7、系10.3、命題10.4 | 体上の可解性と整数条件、元の交差と一次近似の違い。各担当の障害を除いた後に合意の障害が残る | [音源の検算](applications/replay/designs.py)、[整数と第一 Tor](geth/fibers/data/linear.csv)、[移行の初手](geth/probes/README.md)、[横断性の条件](related-work/part3.md) |
| [定理10.10・系10.11](ja/10-deformation.md) | 幅を制限した変更で二重加算を読む条件。幅2の最小総額は項目数の三乗のオーダー | [三項目の全探索](applications/data/history.csv)で幅1、2、3の最小総額は順に6、12、13。[三版の実測](geth/probes/data/history.csv)と[公開範囲ごとの判定](geth/fibers/data/history.csv)は有限の例 |

## 第I部の証拠

[第1章](ja/01-foundations.md)と[第2章](ja/02-archsig.md)の対応。確認者は OpenAI Codex、確認日は2026年12月13日。
この節の入力・証跡・理論・Lean ソースは[固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/9f254df8282529ed6ad6adc0e1537d24b6fbf536)を参照する。
[ArchSig v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig) の計算と Geth の実行記録は区別する。

| 箇所 | 対象・仮定と結論 | 根拠と確認範囲 |
|---|---|---|
| 1.1–1.2 | 宣言と値の Atom、正の式、Law の指定と充足。可換環値の等式には両辺の定義可能性が必要。 | [定義1.1–1.5、式(1.6)、定義1.7](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_1_atoms_laws_theories.md)。[Laws.lean](../../../Formal/SHIGURE/Part1/Laws.lean) の `SHIGURE.Law`、`Law.inputSet`、`Law.Holds`、[RingEquations.lean](../../../Formal/SHIGURE/Part1/RingEquations.lean) の `OrderedEquation.holds_iff_jointInputs_and_residual_zero`。 |
| 1.3 | モデルと構造保存射、正の式の順方向の保存。宣言被覆の重なりで厳密に一致する局所モデルの組立て。 | [定理1.8](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_1_atoms_laws_theories.md)、[定義2.1–2.2](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_2_models_and_morphisms.md)・[定義3.1–定理3.5](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md)。[Model](../../../Formal/SHIGURE/Part1/Models.lean)、[StructureMap.holds_map](../../../Formal/SHIGURE/Part1/StructureMaps.lean)、[DeclarationCover.existsUnique_glue](../../../Formal/SHIGURE/Part1/ContextGluing.lean)。 |
| 1.4–1.5 | 係数変更と実現方式。固定した入力上の多項式等式を満たす量の表示、追加等式の閉部分スキーム、一次変形の線形条件。 | [定義4.1・構成4.2・構成4.8・命題4.10](../../../docs/aat/algebraic_geometric_theory/part_2/chapter_4_coefficient_realizations.md)、[定義5.1–定理5.5](../../../docs/aat/algebraic_geometric_theory/part_2/chapter_5_quantities_and_law_geometry.md)。[Presentation.modelAffinePointEquiv とその自然性](../../../Formal/SHIGURE/Part2/Quantities/Representation.lean)。双対数環での一次展開は[第12章12.3節](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md)の計算を用いて紙上で示す。滑らかさの判定には踏み込まない。 |
| 1.6 | 階数を固定した有限局所自由実現、生成元による基底の選択。 | [定義6.1–定理6.5](../../../docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md)。生成元を選ぶ開集合と遷移写像を用いる紙上の構成。 |
| 1.7 | 基底変換の作用と実現の同型。生成元に依存しない演算と Law のもとでの商スタック。 | [補題6.2、定理6.7](../../../docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md)、[係数の descent](../../../docs/aat/algebraic_geometric_theory/appendix_b_coefficients_and_descent.md)。[realizationQuotientEquivalence](../../../Formal/SHIGURE/Part2/Quotient/RealizationQuotientEquivalence.lean)、[realization_isAlgebraicStack](../../../Formal/SHIGURE/Part2/Quotient/RealizationAlgebraicStack.lean)。 |
| 1.8 | 構造の族上での量の表示。線形な関係と多項式等式を課し、任意の係数変更では残差イデアルの像を取る。 | [定義6.9、定理6.10](../../../docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md)。[StackQuantityProblem.fixedStructureFiber](../../../Formal/SHIGURE/Part2/StackQuantities/RelativeGeometry.lean) は適合する問題とアトラスのもとでの比較。対称代数からの構成と降下は紙上で示す。 |
| 1.9、2.2、2.7 | 観測値から答えが一意に決まる条件と、全候補に有効な編集を選べる条件。 | [定義1.11](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_1_atoms_laws_theories.md)、[構成20.1・命題20.2・定理20.4・構成20.5](../../../docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md)、1.9節の集合上の証明と2.2節のループの追加と削除による反例。[FiberSufficiency.lean](../../../research/lean/ResearchLean/AG/RepairObservationDuality/FiberSufficiency.lean) の `AAT.AG.RepairObservationDuality.decision_sufficient_iff`、`numerical_sufficient_iff` は固定の補正方程式の可否・補正値に関する結果に限る。 |
| 2.1 | 出金機能の有効化後、一人の受取人について両経路の取引直後の残高と出金一覧をそろえる。加算できる箇所は三つに限る。 | [Atom 語彙の定義1.1](../../../docs/aat/algebraic_geometric_theory/part_1/chapter_1_atoms_laws_theories.md)、[EIP と Geth の固定版](geth/README.md)、[配置の生成](geth/variants.py)、[固定した入力のハッシュ](geth/results/inputs.json)。[測定表](geth/results/balances.csv)の `single,a` で三通りの配置を比較し、観測の選択では `empty,a` も使用。 |
| 2.2 | 受取人への出金総額が正なら、残高の要求を満たす配置は二通り。二案は最終残高では識別できず、入口残高で識別できる。 | 本文の代入と場合分け。[Amounts.lean](related-work/Amounts.lean) の `ArchSigPaper.Placement`、`gen`、`replay`、`bad`、`observe` は二値配置・回数・異常・加重増分の定義。単一項目に対応し、入口残高の実測や Go の正しさは含まない。 |
| 2.2、2.6 | 共有係数の一致による復元、有理数上の要求の一次変化、比較できる観測項目の制限。 | 本文の二経路での直接計算。[第11章](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)、[命題12.20](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md)、[九問の条件](experiment.md)。[図2](figures/02-questions.svg)は問いの関係を示す。 |
| 2.4–2.6 | 出金一件に対する八通りの配置での予測と実測、別途実行した出金テスト。対応する入力条件と計算上限、合成・影響分析の機能、コードとの照合。 | [計算仕様 §§2–4](../../../docs/tool/archsig_v0_6_0_io/computations.md)、[集計処理](geth/analyze.py)、[全配置の測定表](geth/results/balances.csv)、[追加テスト](geth/probe_test.go)、[上流テストの記録](geth/results/upstream.csv)、[再現手順](geth/reproduce.md)。機能の記述と、この例での実行を分けた。 |

[文献確認表](references.csv)の第I部の5件は、書誌側のハッシュを EIP・Geth では [Geth の参照版一覧](geth/README.md)、ArchSig では[再現手順](geth/reproduce.md)から、原稿側を[第2章](ja/02-archsig.md)から取る。
第I部の証明は紙上のものとし、Lean は上記の宣言との対応を示す。第I部全体のカーネル検証を主張しない。
第1章の十分性と共通選択に近い研究は[関連研究の「何が観測から決まるのか」](related-work/related.md#何が観測から決まるのか)で比較する。

### 第2章の計算と再現資料

本章の式に対応する入力と、判定に使った出力を以下にまとめる。コマンド欄は計算の種類と主要な引数を示す。入力ファイルや実行環境を含む手順は[予備実験の再現手順](geth/reproduce.md)に記載した。

| 本文 | 実行条件 | 確認する出力 |
|---|---|---|
| 2.3 入力 | [型と量](geth/withdrawal.atoms)、[残高の規則](geth/withdrawal.law)、[観測記録](geth/results/input.archmap) | `Posting`、`Build`、`Replay` は順に共通処理、生成側、再実行側。`sites` に置いた静的観測（`observed`）を `pilot` が引き継ぎ、出金額と実行時の値（`proposed`）を加える。 |
| 2.4 診断 | `verify` で `pilot` を検査 | [検査結果](geth/results/verify.json)の `generated` と `replayed` が各一件の違反。 |
| 2.4 修復 | `solve --change place --optimize scope` と `--change frozen` | [通常](geth/results/place.json)と [C 固定](geth/results/frozen.json)の `evidence.certificates.ariadne` で、消去した内部変数の個数（`eliminated_internal_vars`）、同時に固定すると修復できない箇所の組（`obstruction_hyperedges[].support_edges`）、包含極小な変更範囲（`minimal_scopes`）を確認する。各案の `payload.param_assignments` に係数と入口残高が入る。消去後の方程式は2.3節の式から紙上で導いた。 |
| 2.4 識別 | [識別規則](geth/location.law)で `plan-obs --interpretation locations --target common` を実行 | `hidden` の二分岐で `common` の成否が分かれる。[単一出金の分岐](geth/results/single.archmap)と[応答](geth/results/single.json)、[空の出金一覧に対応する分岐](geth/results/empty.archmap)と[応答](geth/results/empty.json)の `candidates` を照合する。 |
| 2.5 再検査 | `verify --on` で修復後の各案を検査 | 通常の [C 案](geth/results/place-0.json)・[GV 案](geth/results/place-1.json)と [C 固定時の GV 案](geth/results/frozen-0.json)の `verdict` は `established`。`proof_scope.reevaluation_verified` は修復で真、観測選択で偽。識別は分岐の値を直接比較した。 |
| 2.5 費用 | [整数表記](geth/results/place.json)と[分母 1 の有理数表記](geth/results/rational-place.json) | `payload.changed_scope` に値の変わらない項目が含まれるかを調べ、`scope_cost` と実際に係数が変わった箇所数を比較する。 |
| 2.6 実測 | [測定表](geth/results/balances.csv)で `case=single`、`recipient=a` の行を選ぶ | `initial`、`entry_g`、`entry_v`、`final_g`、`final_v` を予測と照合する。[別に実行したテスト](geth/results/upstream.csv)は同じ配置の `TestWithdrawals` 列を参照する。 |

判定の適用条件や探索上限は `proof_scope` で確認する。探索上限による未決（`resource_limit_exceeded`）は不能性の証明に使えない。`proof_scope.source_freshness` は `unchecked` なので、コードの版と入力の対応は[入力ハッシュ一覧](geth/results/inputs.json)で確認する。
第2章末の問いに関連する ArchSig v0.6.0 の機能には、将来要求の `solve --future-req`、公開情報と合成の `compose --visibility` および `compose --merge`、段階移行の `compose --migrate`、影響分析の `diff --impact` がある。第2章で導入した入力を拡張し、[第II部の追加実験](ja/appendix-b-reproduction.md)で使った。[計算仕様](../../../docs/tool/archsig_v0_6_0_io/computations.md)に機能ごとの入力条件を示す。

## 第II部の証拠

第3〜7章の既存の計算と測定資料は[固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/eec2e14b0a24b1380ca1f708e51043af5d2ee439/outreach/paper/shigure)による。確認者は OpenAI Codex、確認日は2026年12月13日。
[理論の固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/838fe690d8d24f20479e2e430a10aa57a0167f52/docs/aat/algebraic_geometric_theory)を参照。数学的結果の証明は本文に、機械検証の範囲は[付録A](ja/appendix-a-lean-correspondence.md)に示す。Geth の実測は、導入版の保存記録の再集計と[固定版からの再実行](ja/appendix-b-reproduction.md)を分ける。ArchSig は v0.6.0 とソースが一致することを確認し、八出発点の求解と項目別の編集の予測を再実行した。

| 箇所 | 対象・仮定と結論 | 根拠と確認範囲 |
|---|---|---|
| [3.1–3.3](ja/03-diagnosis.md) | 一覧全体を加算する三か所の配置。正の出金では経路の一致が四配置、期待値との一致が二配置。差の組は七種類。 | 2.2節と命題1.14からの紙上の計算。[七ケースの定義](geth/probe_test.go)と[実測](geth/results/balances.csv)の `transfer` は通常の取引で5 wei を加え、同一口座に12、30 Gwei を出金。`initial` は取引直後。二口座の配分を交換する例は紙上の比較。 |
| 3.1–3.2 | 空一覧を基準とする効果の分離と、出金額を変数にした二成分の交わり。 | 命題3.1・3.2の仮定と直接証明。1.5節の固定構造上の量のスキーム。二経路の線形和の分解は区間ごとに7.2節で検算。 |
| 3.3–3.4 | 観測五項目からの極小な六集合。二値の全許可範囲の可否は四種類、適用できる符号付き編集には七種類の区別が必要。 | 命題1.14・1.15、命題3.3・3.4、定理3.5。対称差と補集合による証明は、追加・削除に前提条件がある場合。[五項目の全32集合の照合](geth/check_part2.py)。 |
| [4.1–4.4](ja/04-ariadne.md) | 頂点・辺・面が有限個・各経路が有限長のもとでの、固定した線形部分をもつアフィン操作。補正の亜群、局所データからの復元、許可範囲の双対分類。 | [定理11.5〜11.8](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)の頂点・辺・面を用いる場合。設定4.1の有限性のもとで定理4.4・4.6・4.7を合成と射の式から証明し、[Images.lean](related-work/Images.lean) の有限許可範囲 `M : Finset E` と照合。系4.8の二値への復帰は出金の二式に限定。[二値配置の列挙](geth/check_design.py)、[八出発点の結果](geth/results/scopes.csv)。 |
| 4.2、第4章の見取り図 | 命題1.12で使った基底変換と平行移動の関係。 | [1.7節の右作用](ja/01-foundations.md)を一入力の演算に適用。座標を一つ加え、基底を選んだ体上の表示で、対象を設定4.1の行列、射を許された平行移動に限定。[見取り図](figures/04-ariadne.svg)の両分岐は4.4・4.5節、下段は4.6・4.7節の計算。 |
| 4.6–4.7 | 未知の右辺に関する可否、補正の観測下限と三項への分解。 | [定理21.4・21.6・21.17](../../../docs/aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)。定理4.10は可解な点を含むアフィン族と任意の線形測定、定理4.11は全変更で実現できる右辺全体。二値の設計に対する測定数の主張には使わない。 |
| 4.5、7.3 | 同じ列を使って一次の応答を再計算できる。42条件の各八範囲で、以前の可否と異なるのは70件。 | [命題12.20](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md)の双対数環での展開。[条件表](geth/reuse/profiles.csv)の `Q5` のみを[検算](geth/reuse/check.py)。出金ゼロの42件と生成側のみの28件を分ける。 |
| [5.1–5.2](ja/05-composition.md) | 二つの局所案の共有係数の一致と、同じ起点から互いに異なる位置を変える二編集の合成。 | 5.1節の四組と5.2節の紙上の恒等式。[独立に生成した配置](geth/variants.py)の C、GV、CGV、G、V を[上流テスト](geth/results/upstream.csv)と照合。 |
| 5.1 | 必要な境界の公開と、接続写像による全体の欠陥の復元。 | [定理20.22・20.25](../../../docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md)の二部分での計算。定理5.2は設定4.1の二部分での直接証明。禁止辺があると0次の延長が破れる反例を併記。 |
| 5.2–5.4 | 欠陥の混合差分、正常な配置だけでは移れない例、適用不能を含む観測の十分性。 | 命題5.3〜5.5の恒等式・全二値配置・命題1.14。運用中の移行を測ったものではない。 |
| 5.3–5.4 | 導入版の時刻と一覧形式に対する応答。通常の取引を含むときの予測と再観測。 | [Go の直接呼び出し](geth/fork_test.go)と[結果](geth/results/fork.txt)の全九件。通信時の形式は対象外。[測定表](geth/results/balances.csv)の `transfer,a`。 |
| [6.1–6.4](ja/06-test-design.md) | 三つの独立したスイッチの一意な最小編集。非負整数の重み、同一宛先、一ブロックの二増分での検出・件数・編集の決定条件と下限。 | 命題6.1と定理6.2の紙上の証明。[Lean の対応表とハッシュ](related-work/scope.md)および下記の検証範囲。[二項目の観測](geth/positions/data/observed.csv)と[配置](geth/positions/data/outcomes.csv)から[問い別に再集計](related-work/check.py)。 |
| 6.2、6.4–6.6 | 任意の適用可能な符号付き編集、最小総額での重みの一意性、先に一つの和にした場合と複数ブロックの場合の下限。 | 定理3.5を各項目に適用。補題6.3、系6.4、定理6.5は本稿で紙上証明。金額行列は非負整数で事前固定。行数が項目数を割り切るときに上限の最適値と等号条件を決定。 |
| 6.5、図4 | 一項目の七つの値から選ぶ編集と二項目の復号。 | [Law](geth/positions/probe.law)と[全27通りの列挙・候補比較](geth/positions/predict.py)、[選択した編集](geth/positions/data/edits.csv)。図4は `tag=6995e678f1b4`、`base=3` の増分対 (4,6)。[予測](geth/positions/data/predictions.csv)の `00+ 00-`、[配置](geth/positions/data/outcomes.csv)の `25 → 61` に対応。各桁は C、G、V に1、2、4を割り当てた和。 |
| 6.5 | 直接の費用最適化で三つの編集欄が未観測と判定された理由。 | [三値の列挙型](geth/positions/probe.atoms)、[入力の初期化と求解](geth/positions/predict.py)、[未決の応答](geth/positions/data/optimization.json)。v0.6.0 の[変更前の値を取り込む条件](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/optimize_lower.rs#L184-L215)と[数値変換の対象](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/poly_lower.rs#L457-L479)。`Edit.Keep` は入力済みだが、変換先がない。 |
| [7.1–7.2](ja/07-evaluation.md) | 経路をまとめて一判定とした診断112件。正の出金の七例で通常二案と C 固定一案を再検査。 | [判定と測定の比較手順](geth/analyze.py)、[測定表](geth/results/balances.csv)、[21件の配置と費用](geth/results/literals.csv)、[第2章の再検査例](#第2章の計算と再現資料)。九問の実験の[応答索引と保存値](geth/reuse/README.md)はハッシュで突き合わせる。 |
| 7.2（表2）、7.4–7.5（表5） | 区間差448個、逆順の比較16対、八配置と八範囲の照合、入力別の比較と時間の範囲。 | [保存値の検算](geth/check_part2.py)、[ArchSig と二値全探索の照合](geth/check_scopes.py)。`ac7b6a5620ee` の過剰分は `before=6053210714556033` と[入力](geth/positions/position_test.go)からの予測。実測の列は `*_same_root`、`*_before`、`*_after`。 |
| 7.3、図5 | 利用先で重複を除いた件数と提供元別の内訳。 | [集計表](geth/reuse/summary.csv)の `all`、`model`、`before9`、[提供元別の表](geth/reuse/matrix.csv)。図5の New は利用先別の `new`。個別分類を独立に検証できる範囲は[集計の説明](geth/reuse/README.md)に従う。 |
| 7.4–7.5 | 136配置に対する四入力の比較、ソース変更二例、72配置をまとめた計時。 | [予測の適用と出力比較](geth/positions/evaluate.py)、[配置別の照合](geth/positions/data/outcomes.csv)、[二例の選定と再ビルド](geth/positions/static.py)、[上流テストの結果](geth/positions/data/static/results.csv)。[計時方法](geth/positions/batch.py)と[保存表の検算](geth/positions/audit.py)。局所消去と部分再検査は表5・4で別に測定。 |

### 第II部で追加した検算

リポジトリのルートで次を実行する。ArchSig の[参照版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig)と `tools/archsig` の差がないことを確認した。保存済みの Geth の測定表を読み、ArchMap を一時ディレクトリに作る。三係数は配置名から復元した候補値で、新たなコード抽出やソースの鮮度検査を含まない。

```sh
cargo build --offline --locked -j 2 --manifest-path tools/archsig/Cargo.toml --bin archsig --target-dir .tmp/archsig-part2
cd outreach/paper/shigure
python3 -B geth/check_part2.py
work=$(mktemp -d)
bin="$PWD/../../../.tmp/archsig-part2/debug/archsig"
python3 -B geth/check_scopes.py "$bin" > "$work/scopes.csv"
diff -u geth/results/scopes.csv "$work/scopes.csv"
cp -R geth/positions "$work/positions"
python3 -B "$work/positions/predict.py" "$bin"
diff -u geth/positions/data/edits.csv "$work/positions/data/edits.csv"
diff -u geth/positions/data/predictions.csv "$work/positions/data/predictions.csv"
```

オフラインのビルドには依存パッケージを取得済みの Cargo 環境が必要。三つの差分はすべて空。`scopes.csv` の SHA-256 は `e5a929617a99db2e20a916747955d372aa5ed68826feea56d733693910773128`。
`S` は加算なし、`-` は空集合、`none` は空の族。空白は集合の区切りを表す。許可範囲を変えた判定は各証明書の集合と照合し、二値の全探索で確かめた。7.2節で追加した八件の求解と64通りの判定は7.3節の事後集計に含めていない。

### 第6章の形式化の範囲

[Amounts.lean](related-work/Amounts.lean) の `ArchSigPaper` で命題6.1に対応するのは `nearest_spec`、`delta_iff`、一覧への拡張は `list_nearest`。
定理6.2では `detects_pair`、`count_pair`、`count_iff_paths`、`count_iff_edits` が二経路の条件を与える。下限と達成は一経路の `detection_bound`、`count_bound`、`binary`、`ternary` と単射性の同値を併用する。
[付録A](ja/appendix-a-lean-correspondence.md)には、重みの一意性、七進の加重和と複数回の容量の限界を含めた。単一ファイルの検証で末尾の13宣言の公理依存は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まる。
近接研究との比較は[修復に必要な変更範囲](related-work/related.md#修復に必要な変更範囲)と[出金額の下限と件数](related-work/related.md#出金額の下限と件数から編集への移行)を参照する。

## 理論・証明・実装・実証をどう照合するか

一つの主張を四つの側面からたどれるようにする。たとえば「C を変更できなくても修復できる」という主張では、次の順に根拠を示す。

1. **理論**　正の出金があり、加算なしから始める。C を固定する条件は、要求のファイバーを平面 `c = 0` で切ることに対応する。
2. **証明**　`c + g = c + v = 1` に `c = 0` を代入すると `g = v = 1` が必要十分である。したがって G と V の両方への変更許可が必要で、両方あれば足りる。
3. **実装**　[公開タグと同じソースからビルドした ArchSig](geth/reproduce.md) で C を固定すると、[G と V の分担案](geth/results/frozen.json)だけが残り、[元の規則での再検査](geth/results/frozen-0.json)にも通った。
4. **実証**　[Geth の測定表](geth/results/balances.csv)の `single` で、受取人 a の最終残高は C 案でも分担案でも期待どおり 42,000,000,007 wei だった。共通処理の入口では、C 案は 7 wei、分担案はすでに 42,000,000,007 wei だった。

この計算で示せるのは三位置に限った結論である。一般の分類定理の証明、Lean の検証範囲、CLI が返した証跡、実コードのテスト結果にはそれぞれ個別の根拠を付ける。

## Geth の事例で区別する証拠

[予備実験](geth/README.md)で固定した旧版と導入版は、変更された型、呼出し、実際の加算位置の根拠になる。
二つの極小範囲は、実験用の中間版で操作を三か所に制限したときの予測である。
[独立検算](geth/check_design.py)は二値配置と上流の期待残高を扱う。[アリアドネの証跡](geth/results/place.json)、[上流テスト](geth/results/upstream.csv)、[実測結果と限界](geth/results.md)を参照する。

## 第7章の再利用評価

[利用先別の事後集計](geth/reuse/README.md)では、照合専用の利用を含む場合と除いた場合を併記する。
[検算](geth/reuse/check.py)で集計表と第5問の一次条件を確認できる。[個票からの再集計](geth/reuse/recount.py)は26,719項目と11,361参照、5,437試行の応答を検査する。事後の用途分類の妥当性はこの一致だけでは決まらない。

## 出金一覧の追加実験

[最小編集と入力額の下限](geth/positions/README.md)は、位置ごとに独立な二値の加算処理、等しい変更単価、同一宛先への非負整数額、指定した残高観測を仮定する。一つのブロックで両経路の増分対を読む場合の[検出・件数・編集の条件と金額の下限](related-work/06-amounts.md)は、[論文用の独立した Lean ファイルと検証手順](related-work/scope.md)に対応する。加重和と複数ブロックについては[付録Aの対応表](ja/appendix-a-lean-correspondence.md)を参照。
[7件の求解](geth/positions/data/edits.csv)は重み付きの式の候補を与え、[配置別の照合](geth/positions/data/outcomes.csv)で二値配置での実行可能性と最小性を検査する。
[Go ソースでの2例](geth/positions/data/static/results.csv)とテスト設定の変更は別々に数える。診断の所要時間は Geth のテストプロセスで測った。

## 対象と問いの掛け合わせ

[出金とリズムの比較](experiment.md#6-対象と問いを掛け合わせた比較)では、定理20.4 の観測十分性の条件を有限集合上で調べた。
[共通の検算プログラム](compare_fibers.py)は観測値ごとに必要な答えと元の状態を別々に数える。

- Geth では[元の配置](geth/positions/data/outcomes.csv)から正しい二配置への反転数を比較し、[観測記録](geth/positions/data/observed.csv)とテスト ID で対応させる。必要な編集が割れる組数を[既存の集計](geth/positions/data/collisions.csv)の `pair` 欄と照合する。
- リズムでは[付録の検算](applications/check.py)で求めた3連打のない8案に加え、原曲の循環移動8列も含める。いずれの条件でも同じ16列を使う。

共通なのは観測値ごとに答えの一致を調べる判定手順である。Atom 定義や Law は対象ごとに異なる。
この事後比較は記録と全列挙による検算であり、ArchSig の追加実行や Lean による検証は行っていない。

[16マスの追加比較](related-work/08-rhythm.md)は、先行研究の三つの型をもとに回転・反転による同一視を調べた事後分析である。
[全列挙と ArchSig の検査](related-work/rhythm.py)で、生成した64列を対象に三点目の位置3と7を比較する。Lean による検証は行っていない。

## 第III部の証拠

[第8章](ja/08-observation.md)・[第9章](ja/09-repair.md)・[第10章](ja/10-deformation.md)の対応。確認者は OpenAI Codex、確認日は2026年12月13日。
この部の命題・系・定理は紙上で証明した。定理8.2の可換群値の観測は[別のファイル](related-work/GroupReadout.lean)で検証した。適応戦略や他の題材への適用は紙上で示す。
[理論・第I〜II部・既存の測定表の固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/1a9e3fdc8eae2701e7053f343148ada96b87e62d)、
[12例の計算資料の固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/3afae4464c8c2aa515cce5a07aa5c3f9274452a7/outreach/paper/shigure/applications)、
[参照文献と使用箇所](related-work/part3.md)を使う。

| 箇所 | 主張と条件 | 紙上の根拠と計算の範囲 |
|---|---|---|
| 8.1、表8・7 | 3連打を決めても回転と反転で異なる二型が残る | 命題1.14と[8・16マスの比較](related-work/08-rhythm.md)。[表7](compare_fibers.py)は Geth 保存値と8マスの列挙。16マスは[64列で二観測を検査](related-work/rhythm.py) |
| 命題8.1 | 最大一誤答、固定・重複なしの二枚の比較。最小8問 | 二配色の異なる頂点集合を横切る辺を数える。[札](applications/replay/observations.py)は144回答で反転要否を検査し、Python で全グラフを列挙 |
| 定理8.2 | 全三値列と固定した加法的観測で件数と位置の十分性が一致。二倍で消える部分群が各ファイバーの大きさを抑える | 定理6.2の差の構成と半分の差による単射。271設計で件数を CLI と照合。方向の判定数は Python。36目盛りの不可能性は上限の適用 |
| 定理8.3・系8.4 | 全三値列、固定された一回の巡回加法観測。最小の目盛り数、全最小設計の分類と個数 | 半周を作る符号列の一意性と衝突数、位数が三のべきの複素数を使う因数分解。[検算](applications/replay/bridges.py)は1〜3ボタン、2目盛りから全状態数まで143,172設計 |
| 定理8.7、8.4節末 | 7と3の順序、全初手の分類、奇数の表示数の積での固定設計と適応構成の差 | 初手の符号と置換、読みごとの必要十分条件。三ボタンは状態対による検算。反復例は適応設計の最小性を含まない |
| 命題8.6、8.6節 | 二手目の選択肢の積と共通部分、二項目の追加総額は正の額で2 Gwei、0を許すと1 Gwei | 初手の各ファイバーに命題1.14を適用。[時計の戦略](applications/replay/observations.py)は Python の全列挙と[代表設計](applications/data/clock.csv)の CLI 検査を区別。出金は6.1節からの導出 |
| 命題8.8 | 次元上限3、可逆な三行三列のもとでの線形実現の一意性 | 挿入した一文字を含む三行三列の行列を用いた基底の計算。[62表の階数、復元、二モデルの全語検査](applications/replay/observations.py)。結論は線形実現についてのもの |
| 9.1〜3、命題9.1・9.2 | 射影の一致と全体解を区別。二元体上でベルを止める範囲と、操作ごとに保つ条件を比較 | 定理4.7と連結成分の計算。[立方体の全配置とアリアドネ](applications/replay/repairs.py)。CLI の証明書が扱う一回の範囲から移行手順は別に構成 |
| 定理9.3 | 線形方程式の解からの移行。変更幅と可否の識別に必要な任意線形測定数 | 小範囲の核の和による分解。定理4.7に必須変更を一つ加えて操作を生成。二元体の3行4列全4,096行列で到達集合と照合 |
| 命題9.4 | 5行5列の決定的応答で一列を分ける合図が必要十分 | 偶奇の矛盾と応答表の構成。[四条件の求解](applications/replay/repairs.py)では全合図を探索していない |
| 命題9.5・9.7、図7 | 有理数上の輪、無音時の斉次線形式、個別に可解な右辺の変更 | 漸化式、[理論12.5節](../../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md#125-複数lawの導来交差とtor)、Tor の長完全列と線形関数の延長。88問の求解、[音源の再合成](applications/replay/audio.py)、[44条件の診断](applications/data/mixers.csv) |
| 定理9.8 | 個別に可解な線形要求の全体合成、担当対だけで足りる条件、線形比較数の最小値 | 関係空間への制限と完全列、定理4.7と9.3への代入。四音源の625注文と三面の有理解の例を検算 |
| 系9.9 | 項目別に正しい二値配置の移行。手順は上書きのない固定反転列、金額は正の整数 | 三ビットごとの核と部分集合和。1〜4項目で入口の金額を列挙。[移行手順の追加実行](geth/probes/README.md)と比較 |
| 命題10.1、10.3節 | 同じ有理点の二装置の一次の違い、二次への延長、自由な右支点を持つ解の族 | 1.5節の双対数と二次展開。[一次・二次・所定の高さの検査](applications/replay/motion.py)で、二次の係数式は手で導出。有限の解は元の長さの式へ再代入 |
| 定理10.2 | 低次までの係数と補正空間を固定した一段階の延長。元の二式と微分の第一 Tor の違い | 単項式の係数比較と定理9.8、主イデアルの共通部分。高さを2tとした両残差を12次まで検算。級数の収束を仮定しない |
| 10.4、命題10.7、図10 | 連続な角度と離散経路での交換。四位置では一辺の通過回数の偶奇で足りる | 連続版は円の被覆。離散版は内積と符号の積。[八点の接線と経路](applications/replay/motion.py)、[六回の全32経路](applications/data/paths.csv)での観測検査 |
| 命題10.5・系10.6 | 通常運転と可換な演出と置換のべき根の対応。衣装ごとの互換の場合の個数条件 | 巡回分解。[理論9.7節](../../../docs/aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md#97-可換核を持つ群拡大の持ち上げ)は可換核の場合。[全49条件](applications/data/carousel.csv)で非可換核の直接探索も含め、置換列挙と照合 |
| 定理10.8 | 閉じた歩道について後から任意の辺の符号を指定する固定長の記録 | 木の外の通過回数の偶奇。立方体の4,096配置を全閉路の偶奇で区別すると32種類 |
| 定理10.9、10.8節後半 | 全版で同じ整数額を使う項目別配置のモデル。二重加算の記録、変更幅による最小総額、個数の逐次更新 | 版の差の復号、三値列の反転、同じ続きを付ける [Kozen の序論](related-work/part3.md) の議論。[保存値](geth/positions/data/observed.csv)の二項目320行と[変更前の配置](geth/positions/data/outcomes.csv)から一段階を再構成。[構成した三版を実行](geth/probes/data/history.csv)し、実際の開発履歴とは区別 |
| 10.8、表8 | 入口での二案の区別と、途中の違反の記録は異なる | 3章の正の出金と命題5.5のモデル。両履歴の中間版の回数対を手計算。異分野の計算を Geth の測定には含めない |

[追加の有限検算](applications/replay/bridges.py)は Python だけで行い、元の12例の CLI 実行数に含めない。[再現手順](applications/replay/README.md)から[各コマンドの判定](applications/data/results.csv)と生成する JSON をたどれる。自画像と映画の階段は本論には含めない。

### 電光板・リズム・作曲・調律

[応用例](applications/README.md)は有限モデルの計算例である。各例の紙上の議論と[独立検算](applications/check.py)を対応させる。付録固有の結論は Lean 未検証である。

| 例 | 根拠と限界 |
|---|---|
| 電光板 | [ボタンの実装](applications/panel/panel.py)と[変更規則](applications/panel/panel.law)を使い、全消灯からの4解を `check_panel` と `solve_panel` で照合する。読み取りへの転用は作用の対称性に依存する。 |
| リズム | `check_rhythm` で長さ8の二値列を全列挙する。循環する打点列の相関を比較する。 |
| 作曲と調律 | `check_tuning` で6和音の共通音から根音の比を導き、曲の続きと例外にできる組を別々に列挙する。音楽の3例はこの検算で数値を再現し、CLI の再実行は電光板に限る。 |
| ブラウザ試作 | [共通ライブラリ](../../../tools/archsig/crates/common/src/canonical.rs)の `Json` のサイズ検査を作業用コピーで `== 32` から `<= 32` に変更した。対象は `wasm32-unknown-unknown` 上の `rref_field` と `nullspace_basis_field`。試作の動作と配布版の対応状況を区別する。 |

## アリアドネの適用と検算

[専用経路](../../../tools/archsig/crates/compiler/src/solve/ariadne_solve.rs)での全極小範囲の計算には、
`solve --optimize scope`、有理数体または素体上のアフィン等式、複数パッチ、
消去可能な内部変数、常時許容と追加許可の区別、候補と基準値の対応などが必要になる。
費用 0 の常時許容項目と正費用の候補を実際の変更方針に対応させる。

[出力](../../../tools/archsig/crates/compiler/src/solve/ariadne_finalize.rs)の
`certificates.ariadne` で計算経路、`minimal_scopes` で範囲族、`obstruction_hyperedges` で不能証拠の支持を確認する。
支持と検算フラグだけから双対汎関数の係数を読み取ることはできない。
各支持に含まれる候補をすべて固定し、他を許しても解がないかを独立に調べる。
極小範囲ごとの具体解、同じ範囲の全解、実装可能なコード変更はそれぞれ区別する。
