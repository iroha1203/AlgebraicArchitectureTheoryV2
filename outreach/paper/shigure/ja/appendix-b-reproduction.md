# 付録B　実験の再現手順（ArchSig・Geth・異分野）

本付録では、本論の第I〜III部で行ったすべての計算実験と実コード検証を再現するための入力、固定版、コマンド、照合キーをまとめる。命題の Lean 形式化と検証手順は[付録A](appendix-a-lean-correspondence.md)に、本論外の追加計算例は[付録C](appendix-c-additional-examples.md)に置いた。

## B.1　ArchSig の計算と再現

同じ出金例でも、配置から残高を予測する計算と、残高から編集を選ぶ計算では、入力に含めてよい値が違う。各実験で与えた情報と、応答を検算した方法を示す。

### どの答えをどこで得たか

[公開版 v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig)を[固定ソースからビルドする](../geth/reproduce.md)。各行のリンク先に入力生成、コマンドと結果を示す。実行ごとの引数や一時ディレクトリの作り方はその手順に従う。

| 本文 | ArchSig に与えるもの | CLI の答えと独立な照合 |
|---|---|---|
| 2.3〜2.6、7.2 | [三係数、出金額、取引後と入口の残高](../geth/reproduce.md) | `verify` の違反と実測した最終残高を比較。`solve --optimize scope` の[八証明書](../geth/check_scopes.py)から64判定を復元し、二値の列挙と比較 |
| 4.5〜4.7、7.2〜7.3 | [二案の要求方向、許可範囲、観測候補](../geth/directions/README.md) | `solve --future-req` と階数、`--optimize scope,cost` と自由度の分解、`plan-obs --check-fibers` と四つの右辺の組分け |
| 5.1〜5.3、7.3 | [担当別の候補、変更、移行規則](../geth/composition/README.md) | `compose` の公開条件、組立て、合成、移行を列挙と比較。各担当が公開する値を替える実験と、一人が全員の報告を照合する実験を区別 |
| 5.4、7.5 | [変更前のロックと変更後のファイル](../geth/impact/README.md) | `diff --impact` の結果を使った再検査と全件の `verify`。判定を組み合わせるのは Python |
| 6.5、7.4 | [増分から復元した桁](../geth/positions/README.md) | `solve` の候補を27編集と照合し、最小案を選んで再検査。予測に元の配置は渡さない |
| 7.5 | [同じ有理数系の局所消去と全体消去](../geth/elimination/README.md) | 全体消去には計測用の変更を加えた。局所側を無改変版と照合し、両方式の解を元の式に代入 |
| 第III部 | [十二例](../applications/replay/README.md)と[出金への適用](../geth/fibers/README.md) | 追加の追試選択、配置と履歴の識別、トレースからの復元、整数の障害、第一 Tor を有限列挙、代入、Geth の別入力と比較 |

### 同じ値をどう書いたか（数値表記と費用欄）

2.5節で、変更前後の値を直接比較した理由を示す。加算なしの配置で、全数値を整数表記（`7` など）と分母1の有理数表記（`7/1` など）にして同じ問いを解いた。[二入力の実行手順](../geth/reproduce.md)と[再計算の応答](../geth/directions/README.md)を参照されたい。

| 修復案 | 係数が変わった箇所 | 整数表記での費用 | 有理数表記での費用 |
|---|---|---:|---:|
| C | C | 3 | 1 |
| GV | G、V | 3 | 2 |

証明書の極小範囲と各解の係数は同じだった。整数表記では、値の変わらない係数まで `changed_scope` に入った。[v0.6.0 のソース](../geth/results.md)と同一のツールをリポジトリの基準版でもビルドして、同じ差を確認した。値域を有理数にしただけでは、この表記の影響を排除できない。

### 未決と反例の読み方

6.5節では追加・維持・削除に三値の列挙型を使った。費用の最適化で[変更前の値を読み込む処理](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/optimize_lower.rs)は列挙型を数値として扱わず、維持で初期化した三欄が[未観測と報告された](../geth/positions/data/optimization.json)。次に整数で表し、各欄を負の1から1までに制約した。この場合も七件すべてで[整数不等式が適用外](../geth/directions/int.law)となった。どちらも編集が存在しないという判定には使えない。本文の七案の最小性は命題6.1と[全列挙](../geth/positions/predict.py)に基づく。

8.6節では、四つの三値の桁を自由に選べる81候補を一度に渡すと、計算上限により未決となった。初回の読みに整合する候補へ絞ってから、二手目を比較した。[適応観測の実行記録](../geth/fibers/README.md)では、一つの共通解があるかという総合判定と、読取りを使えば解を選べるかという決定木の検査を分ける。前者の反証と後者の成立は両立する。

## B.2　Geth を使った検証の再現

### どの版で何を変えたか

[EIP-4895 導入直前の旧版](https://github.com/ethereum/go-ethereum/commit/2b57a27d9e2865d3a82ab8f57eb1d80e23e1cd3c)には、出金一覧を引数として渡せない。
[導入版](https://github.com/ethereum/go-ethereum/commit/2a2b0419fb966c54fb86b17bbccea743a45b4d2a)は共通処理で出金額を加える。
導入版から加算だけを取り除いた「加算なし」の版が、配置の修復とブランチのマージの起点である。これらは上流に存在した不具合の履歴とは異なる。

1. [準備手順](../geth/reproduce.md)で二版を取得し、親コミットを照合する。実験はローカルのテストチェーンで行う。Geth のテストノードには一時ポートが必要になる。
2. [配置の作成](../geth/variants.py)では共通処理 C、生成側 G、再実行側 V ごとに、導入版の加算ループを置くかどうかを変える。[入力のハッシュ](../geth/results/inputs.json)と[二口座の測定表](../geth/results/balances.csv)が最初の比較の基準である。
3. [倍率、独立ブランチ、旧新の受け渡し](../geth/transitions/README.md)の手順で、変更差分、二親のマージ、ブロックの直列化と再実行、上流テストの結果を得る。同じ手順で [Hive の出金テスト](https://github.com/ethereum/hive/blob/e2595c839552ef340940f82de36096e6f36225f9/simulators/ethereum/engine/suites/withdrawals/tests.go)の一覧生成と期待残高を取り込み、プロセス内の JSON-RPC と直接呼出しを照合する。
4. [項目別の切替](../geth/positions/README.md)は別のテスト用変更である。二項目は全64配置、16項目は一様な八配置と固定した64標本を使う。[入口・追試・移行・履歴の測定](../geth/probes/README.md)でもこの区別を保つ。履歴は同じ親状態から各版を検査した順序であり、実運用のチェーンの進行を表さない。
5. [取引と出金の列](../geth/fibers/README.md)では推定に用いた長さ3までと検査用の長さ4を分ける。各系列の先頭で残高と配置をそろえる。

### 表の一件を再構成する

| 箇所 | 記録を結ぶキー | 比較の単位 |
|---|---|---|
| 7.2節 | [配置・入力・受取人](../geth/results/balances.csv) | 二経路を合わせて112件。区間ごとの残差は一件につき四つ |
| 7.3節 | [提供元と利用先](../geth/reuse/README.md)の識別子、応答のハッシュ | 利用先で重複を除く。追加実験はこの比率に含めない |
| 7.3節の要求変更 | [一次計算](../geth/directions/comparisons.csv)の起点・額・変化率・範囲と[二値到達](../geth/transitions/data/reach.csv)の目標倍率 | 変化率に1を加えたものが目標倍率。同じ条件の行だけを比較 |
| 7.4節 | [配置の識別子](../geth/positions/data/outcomes.csv)と確認入力 | 136配置に四入力。編集が不要な六配置も含む |
| 7.5節 | [影響範囲](../geth/impact/README.md)の変更・対象・規則 | 一経路ずつ28件を八条件。実測済みの最終残高は照合専用 |
| 8.6、9.7、10.8節 | [配置、反転幅、履歴、版](../geth/probes/README.md)と[観測条件](../geth/fibers/README.md) | 同じ読取りに異なる答えが残る組を数える。三版の実験と任意長の証明を区別 |

実行時間は同一環境でも変動する。判定、再抽出した箇所、入力、出力の比較を先に行い、時間と最大常駐メモリは測定ごとに集計する。ブロック検証前の拒否に残高差は定義されない。出金0の実行で実際に記録した増分0とは区別する。

### 再利用の個票を突き合わせる

7.3節の[個票](../geth/reuse/ledger.csv.gz)は26,719件である。観測21,517件、規則58件、計算結果5,142件のほか、先行する問いがなく分母に入らない Q1 の二規則を含む。たとえば Q2 の `C/before/a/entry_g` と `C/before/a/entry_v` は、同じ値7を別の入口で測った二件である。

[提供元との対応](../geth/reuse/edges.csv.gz)11,361件と[応答](../geth/reuse/responses.csv.gz)5,437試行を個票に結び直すと、[利用先別](../geth/reuse/summary.csv)・[提供元別](../geth/reuse/matrix.csv)の全欄が再現された。一つの項目に複数の提供元がありうるので、対応の本数と利用先での件数は区別する。同じ入力に対する応答の重複295件をまとめる前の再利用率は757 / 5,437（13.92%）、まとめた後は757 / 5,142（14.72%）である。[検算手順](../geth/reuse/README.md)で確かめるのは集計の再現性であり、事後に分類した用途の妥当性は別に検討する必要がある。

## B.3　異分野の計算実験の再現（第III部）

第III部（第8〜10章）で扱った12の計算例とリズムの追試は、すべて [ArchSig v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0) と Python による独立検算で再現できる。各例は理想化したモデルであり、物理装置の測定や Lean での一般定理の検証は含まない（第8章の定理8.2を除く）。

| 章 | 対象 | 入力生成・検算スクリプト | 期待結果・抜粋データ |
|---|---|---|---|
| 第8章 | リズム（8マス・16マス） | [rhythm.py](../related-work/rhythm.py)、[compare_fibers.py](../compare_fibers.py) | [rhythm.csv](../related-work/rhythm.csv) |
| 第8章 | 五枚の札・一つの時計・二つの時計・赤青の箱 | [observations.py](../applications/replay/observations.py)、[bridges.py](../applications/replay/bridges.py)、[designs.py](../applications/replay/designs.py) | [results.csv](../applications/data/results.csv)、[clock.csv](../applications/data/clock.csv) |
| 第9章 | 三枚の影・ベルのキューブ・二人の旗振り師・音源の輪・無音の制約 | [repairs.py](../applications/replay/repairs.py)、[audio.py](../applications/replay/audio.py)、[bridges.py](../applications/replay/bridges.py)、[designs.py](../applications/replay/designs.py) | [results.csv](../applications/data/results.csv)、[mixers.csv](../applications/data/mixers.csv)、[demo4.wav](../applications/data/demo4.wav) |
| 第10章 | 二本の棒・円形舞台の双子・仮面のメリーゴーラウンド・三項目の履歴探索 | [motion.py](../applications/replay/motion.py)、[bridges.py](../applications/replay/bridges.py)、[history.py](../applications/replay/history.py) | [results.csv](../applications/data/results.csv)、[paths.csv](../applications/data/paths.csv)、[carousel.csv](../applications/data/carousel.csv)、[history.csv](../applications/data/history.csv) |

一括再現の手順とコマンド一覧は[追試の手順](../applications/replay/README.md)に、12例の設計ノートと出金処理への対応表は[異分野の計算実験ノート](../applications/experiments.md)にまとめた。
