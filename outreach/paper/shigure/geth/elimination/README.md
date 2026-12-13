# 同じ有理数の方程式を、分けて消す場合と一度に消す場合

[第7章](../../ja/07-evaluation.md)の比較では、キャッシュを使って一か所の要求を変えたとき、局所消去で再計算する行数は減った。
同じ条件で全体を一度に消去した場合と比べると、実行時間の中央値は三規模とも局所消去の方が長かった。
[各条件の集計](summary.csv)と[120回の個票](data/trials.csv)から、処理量・時間・メモリを別々に確認できる。

## 入力と予測

出発点は加算なし。生成と再実行で必要な倍率を $`(t,1)`$ とし、生成だけを $`t=1`$ から $`t=2`$ に変える。
補正する係数は三つ。入口などの中間残高は式から決まるため、どの許可範囲でも変えてよい。
分割の有無で Atom 定義・Law・ArchMap は変えない。[生成元](models.py)は次の三入力を構成する。

- 2パッチでは[出金の Law](../withdrawal.law)と[保存した有理数入力](../results/rational-input.archmap)を使う。静的情報は保存値からの転記として扱う。
  取引直後7 wei、出金42 Gwei。変更は生成側の最終残高の要求式だけに加える。
- 8・64パッチでは、生成、再実行をそれぞれ4・32段にした合成入力を使う。各段で八件ずつ四組の額を読み、その段の総額を求める。
  64パッチでは係数の組が1対象、段が64対象、金額の組が256対象で、計321対象・2,177個の有理数値となる。
  これらは消去の規模を変えるための数値例で、Geth の実行記録は2パッチの入力にだけ使う。

合成入力では、一経路ごとに段を0から数え、段 $`i`$ の32件に $`1+((32i+j)\bmod 13)`$（$`0\le j<32`$）を与え、和を $`d_i`$ とする。
前段の出力を $`y_{i-1}`$、各経路の係数を生成で $`a=g`$、再実行で $`a=v`$、共通係数を $`c`$ として

```math
y_{-1}=7,\qquad x_i=y_{i-1}+a d_i,\qquad y_i=x_i+c d_i
```

を課す。最終段だけは $`y_i`$ の位置に要求値を置く。生成では $`7+t\sum_i d_i`$、再実行では $`7+\sum_i d_i`$ である。
両経路に同じ正の総額があるから、どの規模でも係数に残る条件は $`c+g=t,\ c+v=1`$ となる。

**独立な検算**　C、G、V の変更禁止はそれぞれ $`c=0,t,1`$ を課す。禁止した箇所が指定する値が二種類以上なら不能、一種類以下なら可能である。
この規則で全八範囲を判定し、ArchSig の不能支持との交わりによる判定、極小範囲を含むかによる判定と比較する。
さらに各候補で変数と代入先の値が一致することを確認し、復元した全変数を各段の元の式へ有理数で再代入する。

| 必要な倍率 | 可能な範囲 | 極小範囲と対応する補正後の係数 (C,G,V) |
|---|---:|---|
| (1,1) | 5/8 | C (1,0,0)、GV (0,1,1) |
| (2,1) | 4/8 | CG (1,1,0)、CV (2,0,−1)、GV (0,2,1) |

三規模・二要求で48件の可否すべてが一致し、各方式とも15解すべてが再代入を通った。重複実行を件数に加えていない。
例えば CV では2パッチの再実行の入口が −41,999,999,993 wei になる。有理数上で許した値である。
二値のループ配置に限れば変更後に許される点は CG だけであり、負または2の係数を持つ解の実装可能性はここでは扱わない。

## 比較方法

[ArchSig v0.6.0 の分割処理](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/ariadne_solve.rs)は
`expose` が一つでも対象ごとに再分割しうる。単一パッチのままでは通常のアリアドネの呼び出し条件を満たさない。
そこで[計測用の変更](instrument.py)を一時コピーだけに加え、同一の実行ファイルで以下を比較した。

- **局所**（`PAPER_MODE=local`）は標準の分割を使う。各段で入口を `expose` の読取り項目とする。全六入力の標準出力が、無改変版を `--no-cache` で実行した結果とバイト単位で一致することを検査する。
- **全体**（`PAPER_MODE=global`）は、分割が可能と判定された後、消去の直前に元の全行を一つのパッチにまとめる。
  中間残高を同じアルゴリズムで一括消去し、同じ双対分類・解の復元・再評価を行う。通常版にこの切替はない。最初の分割と全行の再編成の時間も含む。
- 両方式とも標準エラーに[既存のキャッシュ統計](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/ariadne_cache.rs)と、再消去した葉の元の行数を出す。
  合成の再計算数を別に数える。行数は全体の読み込み量や演算回数を意味しない。2・8・64パッチで消去した内部変数は順に2・14・126個で、キャッシュ命中時も復元対象は同じである。

[計測](bench.py)では無改変版と計測版の予備実行後、局所・全体とキャッシュ有・無を組み合わせた四条件の順序を巡回し、各条件で4回測る。
一回ごとに独立した空の作業場所で初回、同じ場所で生成要求を変更した回、キャッシュ有ではさらに同じ変更後の入力を繰り返した回を測る。
反復は[コマンド単位のキャッシュ](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/compiler/src/solve/mod.rs)が使える。
木の処理に入っていないことを統計出力がないことと応答の一致から確認し、葉・合成の命中と再計算をすべて0と記録した。
`--no-cache` では毎回全行を消去した。

時間は CLI 起動から終了までの実時間、最大 RSS は子プロセスの `wait4` が返す最大常駐メモリである。
入力の生成、ビルド、Python の検算を除く。計算と入出力、OS のファイルキャッシュ、同じ機械で動く別処理の影響は分離していない。
表は各4回の中央値。個別の最大 RSS のうち最大の値も集計ファイルに残した。

| 変更時、キャッシュ有 | 葉の再消去行数（局所 / 全体） | 再計算した合成数（局所 / 全体） | 時間 ms（局所 / 全体） | 最大 RSS MiB（局所 / 全体） |
|---|---:|---:|---:|---:|
| 2パッチ | 2 / 4 | 1 / 0 | 27.39 / 25.39 | 24.23 / 24.11 |
| 8パッチ | 2 / 16 | 3 / 0 | 77.28 / 60.97 | 31.79 / 31.73 |
| 64パッチ | 2 / 128 | 3 / 0 | 2639.49 / 547.87 | 61.57 / 67.85 |

[別の120回の再測定](data/replay.csv)では全試行で入力・応答のハッシュと計算件数が対応する初回の試行と一致した。
64パッチの変更時の中央値は局所2640.25 ms、全体547.93 ms だった。表は最初の120回だけを使った。

64パッチでは63葉と60合成を再利用できた。それでも[木の構築](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig/crates/shigure/src/algebra/ariadne.rs#L476-L573)は実行される。
64個から2個まで各段で全対を調べるため、合成相手の比較だけでも計43,680対になる。各処理の時間寄与はこの実験からは特定できない。

## 再現

[集計プログラム](report.py)は保存した応答だけでも動作する。リポジトリのルートから次を実行する。

```bash
P="$PWD/outreach/paper/shigure/geth/elimination"
python3 -B "$P/report.py" "$P/data" | diff -u "$P/summary.csv" -
python3 -B "$P/report.py" "$P/data" replay.csv
diff -u <(cut -d, -f1-13 "$P/data/trials.csv") <(cut -d, -f1-13 "$P/data/replay.csv")
```

個票の `n`、`target_g`、`mode` から [保存応答](data/) の `n-target_g-mode.json` を引く。
`input_sha256` は Atom 定義、Law、ArchMap の順で各 UTF-8 文字列の末尾に NUL を一つ加えて連結したもの、`output_sha256` は標準出力全体の SHA-256 である。
再実行には Bash、Python 3.11 以上、macOS または Linux、Rust と対象コミットが必要になる。

```bash
set -euo pipefail
P="$PWD/outreach/paper/shigure/geth/elimination"
mkdir -p .tmp
D=$(mktemp -d "$PWD/.tmp/elimination.XXXXXX")
git archive cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee tools/archsig | tar -xf - -C "$D"
A="$D/tools/archsig"
(cd "$A" && cargo build --locked -j 2 --bin archsig)
python3 -B "$P/instrument.py" "$A" "$D/comparison"
python3 -B "$P/bench.py" "$A/target/debug/archsig" "$D/comparison/target/debug/archsig" "$D/data"
python3 -B "$P/report.py" "$D/data" > "$D/summary.csv"
diff -u <(cut -d, -f1-7 "$P/summary.csv") <(cut -d, -f1-7 "$D/summary.csv")
diff -u <(cut -d, -f1-13 "$P/data/trials.csv") <(cut -d, -f1-13 "$D/data/trials.csv")
```

実測環境は macOS 27.2.1 arm64、Python 3.14.0、rustc 1.92.0 の開発用ビルド。
実行ファイルの SHA-256 は無改変版が `e4605c246dc4cadbcdc49bc8fec7719154b9b10a8ee811ed9bc01d2c09888bf9`、
計測版が `8d8dc056858f8104c48e3b29f6642853e544193268681fa8847841a8e0b757d8`。
ビルド先で実行ファイルのハッシュが変わりうる。比較するのは入力と応答、消去と合成の件数である。
