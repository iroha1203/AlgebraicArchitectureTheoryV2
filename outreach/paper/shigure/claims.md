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
[検算](geth/reuse/check.py)で集計表と第5問の一次条件を確認できる。個々の利用関係の独立確認には元の項目別記録と入力・応答が必要である。

## 出金一覧の追加実験

[最小編集と入力額の下限](geth/positions/README.md)は、位置ごとに独立な二値の加算処理、等しい変更単価、同一宛先への非負整数額、指定した残高観測を仮定する。一つのブロックで両経路の増分対を読む場合の[検出・件数・編集の条件と金額の下限](related-work/06-amounts.md)は、[論文用の独立した Lean ファイルと検証手順](related-work/scope.md)に対応する。加重和だけを読む場合と複数ブロックの下限は紙上の議論である。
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

## 第8〜10章と付録A の証拠

[異分野の計算実験](applications/experiments.md)は RQ2 の探索資料である。第6章の出金モデルと同じ定理を
そのまま他の対象に適用できるかは、観測、許す故障、変更の単位、量化範囲をそろえて判断する。

| 対象 | 証拠と主張できる範囲 |
|---|---|
| 第8章　観測と識別 | [時計の復号表](applications/data/clock.csv)は27状態での一つの適応戦略。逆順での不可能性は別の戦略列挙による。[赤青の箱](applications/experiments.md#赤青の箱)の全語検査は復元した線形モデルが対象。 |
| 第9章　修復と合成 | [立方体](applications/experiments.md#ベルのキューブ)の許可範囲と、複数操作を順に実行した後の整合性を別に調べる。[音源の診断表](applications/data/mixers.csv)は規則の組分けと指定した出力に依存する。 |
| 第10章　変形と可能性 | [二本棒の二次条件](applications/experiments.md#二本の棒)の導出は手計算。[双子の経路](applications/data/paths.csv)は有限列。[仮面の判定](applications/data/carousel.csv)は指定した置換ごとの計算。 |

上記の[異分野の14例](applications/experiments.md#再現資料の収録範囲)について、収録した再現資料は抜粋CSV 4表のみである。
ArchSig の入力ファイル、CLI の実行手順と出力の証跡、Python の列挙・検算スクリプトはリポジトリに未収録である。
本文の執筆前に、採用する例ごとにこれらの資料と期待結果をそろえ、査読前に別の環境で再実行して照合する。

これらの実験から得た一般化の候補は
Lean 未検証であり、新規性も未確認である。汎用計算エンジンへの展望は、これらの事例に基づく研究上の見通しとして述べる。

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
