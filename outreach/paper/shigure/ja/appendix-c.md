# 付録C　ArchSig の計算と再現

同じ出金例でも、配置から残高を予測する計算と、残高から編集を選ぶ計算では、入力に含めてよい値が違う。各実験で与えた情報と、応答を検算した方法を示す。実コードの版と実行条件は[付録D](appendix-d.md)にまとめた。

## C.1　どの答えをどこで得たか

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

## C.2　同じ値をどう書いたか

2.5節で、変更前後の値を直接比較した理由を示す。加算なしの配置で、全数値を整数表記（`7` など）と分母1の有理数表記（`7/1` など）にして同じ問いを解いた。[二入力の実行手順](../geth/reproduce.md)と[再計算の応答](../geth/directions/README.md)を参照されたい。

| 修復案 | 係数が変わった箇所 | 整数表記での費用 | 有理数表記での費用 |
|---|---|---:|---:|
| C | C | 3 | 1 |
| GV | G、V | 3 | 2 |

証明書の極小範囲と各解の係数は同じだった。整数表記では、値の変わらない係数まで `changed_scope` に入った。[v0.6.0 のソース](../geth/results.md)と同一のツールをリポジトリの基準版でもビルドして、同じ差を確認した。値域を有理数にしただけでは、この表記の影響を排除できない。

## C.3　未決と反例の読み方

6.5節では追加・維持・削除に三値の列挙型を使った。費用の最適化で[変更前の値を読み込む処理](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/optimize_lower.rs)は列挙型を数値として扱わず、維持で初期化した三欄が[未観測と報告された](../geth/positions/data/optimization.json)。次に整数で表し、各欄を負の1から1までに制約した。この場合も七件すべてで[整数不等式が適用外](../geth/directions/int.law)となった。どちらも編集が存在しないという判定には使えない。本文の七案の最小性は命題6.1と[全列挙](../geth/positions/predict.py)に基づく。

8.6節では、四つの三値の桁を自由に選べる81候補を一度に渡すと、計算上限により未決となった。初回の読みに整合する候補へ絞ってから、二手目を比較した。[適応観測の実行記録](../geth/fibers/README.md)では、一つの共通解があるかという総合判定と、読取りを使えば解を選べるかという決定木の検査を分ける。前者の反証と後者の成立は両立する。
