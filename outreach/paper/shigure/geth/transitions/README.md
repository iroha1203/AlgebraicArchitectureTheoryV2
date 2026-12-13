# 倍率を変える、二案を統合する、旧版と導入版を接続する

[第4章](../../ja/04-ariadne.md)の二経路の式と[第5章](../../ja/05-composition.md)の合成・移行を、
[固定した Geth](../README.md) の生成処理と再実行処理で確かめる。ここでの予測は式の代入と二値配置の列挙で求めた。
[第7章](../../ja/07-evaluation.md) の ArchSig による一次計算とは入力の制約が異なる。

## Q5　倍率を変えられる場所

受取人の初期残高を7 wei、取引を0件とし、有効化時刻に空の一覧または42 Gwei の出金一件を与えた。
生成したブロックを RLP（Geth のブロックの直列化形式）に書き出し、初期状態から独立に再実行した。
[実測表](data/runs.csv)には両残高、状態ルート、手続き `ValidateState` の結果、
仮想要求への適合と、実際の上流テスト `TestWithdrawals` の合否を別々に記録した。
上流テストは独自に32・33 Gwei を二口座に送る。各版につき一度実行し、同じ結果を二行に併記した。

[加算位置の変更](../variants.py)に加え、既設のループが使う単位換算定数を
`params.GWei` から `2 * params.GWei` に変更した。係数に付けた2はこの変更を示す。
正の出金について、増分の単位は Gwei である。

| 版 | 生成・再実行の予測 | 実測 | 状態の検証 | 上流テスト |
|---|---|---|---|---|
| C、GV | 42、42 | 42、42 | 成立 | 合格 |
| C2、G2V2 | 84、84 | 84、84 | 成立 | 残高違反 |
| G2V | 84、42 | 84、42 | 状態ルート不一致 | ペイロード拒否 |

例えば G2V は「生成だけ2倍」の残高を返す。しかし、生成と再実行で同じ状態ルートを要求する限り、ブロックは検証を通らない。
逆に C2 なら生成だけ2倍にすることはできない。両経路を2倍にする要求には C2 と G2V2 のいずれでも応じられる。
一覧が空なら全版で両残高が7 wei にとどまった。

**ループの有無だけを変える対照。** [到達可能性の比較](data/reach.csv)では、出発点2案、変更できる範囲8通り、
目標倍率2組、入力2種類の64通りを調べた。S は空集合、21 は生成2倍・再実行1倍、22 はともに2倍を表す。
許可外のビットを出発点と等しく保った全配置を列挙し、式の予測と実測表の残高からそれぞれ適合する到着点を抽出した。
64通りで到着点の集合が一致した。これは八配置の実測値を条件を変えて利用した比較である。

- 42 Gwei での到達は12/32通り。21 の到着点は CG だけで、C からは G、GV からは C と V の変更を要する。
  22 の到着点は CGV だけで、C からは G と V、GV からは C を要する。
- 空一覧では32/32通り。倍率を識別できず、どの出発点でも変更なしで条件に合う。

## Q7　マージに成功した後のテスト

導入版 H から加算を外した S を共通の起点に、C・GV・G・V の四ブランチを作った。
Git の管理対象は `consensus/beacon/consensus.go` と `core/state_processor.go` の二ファイルである。
各組で同じ祖先を確認し、左側のブランチから分岐し直して右側を `git merge --no-ff` した。
[マージ記録](data/merges.csv)の識別子はこの実験用 Git リポジトリのものである。
いずれも二つの親を持ち、手で競合を解消した箇所は0件だった。統合した両ファイルが予測した配置と一致することを照合し、
統合直後のソースに対して上流テストと残高の実測を行った。

| 統合 | 左・右の上流テスト | 実測増分（生成、再実行、Gwei） | 状態ルート | 統合後の上流テスト |
|---|---|---|---|---|
| C + GV | 合格、合格 | 84、84 | 一致 | 残高違反 |
| G + V | 失敗、失敗 | 42、42 | 一致 | 合格 |
| C + G | 合格、失敗 | 84、42 | 不一致 | ペイロード拒否 |

[実測表](data/runs.csv)の `+` を含む行が実際の統合、CGV・GV・CG が同じ三配置の別の作り方に対応する。
いずれの組でも二つの作り方で残高、検証結果、上流テストが一致した。ブランチは同じ作成手順で機械的に生成した。

## Q8　一覧の表現はいつ両立するか

時刻10を有効化時刻とし、各ブロックを同じ初期状態の直後に生成した。
旧版 P の入力には出金引数がない。導入版 H は時刻9に一覧なし、10と11に空一覧または42 Gwei 一件で生成した。
[組合せ別の結果](data/mixed.csv)の `gwei` は総額であり、一覧の有無を区別するには生成版と時刻も使う。
8個のブロックのそれぞれを両版に渡した16比較で、同じブロックの RLP の SHA-256 を照合できる。

| 生成 → 受信 | 時刻9 | 時刻10、11 |
|---|---|---|
| P → P、H → H | 両方とも一致 | 6件とも一致 |
| P → H | 一致 | 2件とも出金一覧のハッシュ欠落でヘッダ検査が拒否 |
| H → P | 一致 | 空一覧を含む4件ともヘッダの要素が多すぎて RLP 復号が拒否 |

「一致」はヘッダと本体の検査を通り、再実行の残高と状態ルートが生成値に一致したことを指す。
再実行に達しない6件では、再実行の二欄を空にした。旧版との接続では、残高に差が出る前にブロックの形式が問題になる。

### Hive の出金例による外部照合

固定した [Hive のテスト](https://github.com/ethereum/hive/blob/e2595c839552ef340940f82de36096e6f36225f9/simulators/ethereum/engine/suites/withdrawals/tests.go#L90-L163)
から出金一覧を作る関数と口座残高の期待値を計算する関数を取り出し、H のテスト用ノードで動かした。
各ケースでテストチェーンを作り直し、Go メソッドの直接呼出しと同一プロセス内の JSON-RPC で
生成依頼、生成物の取得、同じ生成物の検査を行った。[記録](data/hive.csv)の金額は wei である。

有効化時刻には、空一覧、64件を一口座へ、64件を二口座へ交互に、二口座へ0と1 Gwei を交互に64件の四条件を試した。
前二つの非空条件で一件の金額は1 Gwei である。各呼出し方法とも二口座の残高は8/8件で期待値に一致した。
これは出金加算の対照であり、ここでの64件を合意層が実際に供給できるとは仮定しない。

一方、1秒前の空一覧では、
[Hive の事前条件の検査](https://github.com/ethereum/hive/blob/e2595c839552ef340940f82de36096e6f36225f9/simulators/ethereum/engine/suites/withdrawals/tests.go#L724-L758)
が期待する RPC エラー `-32602` が二つの呼出しのいずれでも出なかった。
`engine_forkchoiceUpdatedV2` は `VALID` を返し、生成物は空一覧を含んでいた。
それを渡した `engine_newPayloadV2` は [出金一覧のハッシュがあるため](data/hive-reasons.txt) `INVALID` を返した。
これは RPC 自体が正常に返した検証結果である。生成依頼が成功しても同じ版がブロックを受理するとは限らない。
Hive 本来の設定との違いは、Geth のテストチェーンを使い、後段で空一覧を改めて挿入する代わりに同じ空一覧を持つ生成物を使った点にある。
Hive のコンテナやネットワーク同期を含む試験、現行版 Geth の判定はこの比較の対象に含めない。

## 再現

macOS 27.2.1 arm64、Go 1.21.0、Git 2.42.0、Python 3.14.0 で実施した。Python のアサーションを有効にして実行する。
下記はリポジトリのルートで Bash を使う。[実験本体](run.py)は実験用コピーに[追加テスト](transition_test.go)を置く。
`P` と `H` は[予備実験の準備](../reproduce.md)と同じソースである。
テストノードには一時 TCP ポートが必要である。実ネットワークへ取引は送らない。

```bash
set -euo pipefail
T="$PWD/outreach/paper/shigure/geth/transitions"
python3 -B "$T/check.py"  # 保存表だけの照合
mkdir -p .tmp
D=$(mktemp -d "$PWD/.tmp/transitions.XXXXXX")
export GOCACHE="$D/cache" GOMODCACHE="$D/mod" GOMAXPROCS=2
git init -q "$D/source"
git -C "$D/source" fetch --depth=2 https://github.com/ethereum/go-ethereum.git 2a2b0419fb966c54fb86b17bbccea743a45b4d2a
test "$(git -C "$D/source" rev-parse FETCH_HEAD^)" = 2b57a27d9e2865d3a82ab8f57eb1d80e23e1cd3c
mkdir "$D/H" "$D/P"
git -C "$D/source" archive FETCH_HEAD | tar -xf - -C "$D/H"
git -C "$D/source" archive FETCH_HEAD^ | tar -xf - -C "$D/P"
python3 -B "$T/run.py" "$D" "$D/run"
for f in runs reach mixed merges; do diff -u "$T/data/$f.csv" "$D/run/data/$f.csv"; done
git init -q "$D/hive"
git -C "$D/hive" fetch --depth=1 https://github.com/ethereum/hive.git e2595c839552ef340940f82de36096e6f36225f9
python3 -B "$T/run_hive.py" "$D" "$D/hive" "$D/external"
for f in hive.csv hive-reasons.txt; do diff -u "$T/data/$f" "$D/external/$f"; done
```

`$D/run` に各試行の `.diff`（S からの差分）、RLP ファイル、テストログと二ファイルの Git 履歴が残る。
[外部照合のスクリプト](run_hive.py)は対象ソースの SHA-256 を確認してから[照合テスト](hive_test.go)を組み立てる。
`$D/external/hive.log` から抜き出した `EXT` と `REASON` の行が外部照合の結果に対応する。
