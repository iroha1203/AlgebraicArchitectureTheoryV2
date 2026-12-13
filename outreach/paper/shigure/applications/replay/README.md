# 第III部の再現手順

第8〜10章に採用した[異分野の12例](../experiments.md)を、[ArchSig v0.6.0 の固定版](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/tree/cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee/tools/archsig)と Python 3.11 以上の標準ライブラリで再計算する。リズムと Geth の比較は別の二つのコマンドで検査する。Lean、Geth、音響機器は使用しない。

## 実行

リポジトリのルートで実行する。最初の比較で差分が出る版では、公開タグのソースを別に展開してビルドし、その実行ファイルを指定する。実行記録を保存するディレクトリは存在しないものを指定する。

```bash
git diff --exit-code cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee HEAD -- tools/archsig
cargo build --release --locked --manifest-path tools/archsig/Cargo.toml --bin archsig
paper=outreach/paper/shigure
binary=tools/archsig/target/release/archsig
mkdir -p .tmp
python3 -B "$paper/compare_fibers.py"
python3 -B "$paper/related-work/rhythm.py" "$binary"
python3 -B "$paper/applications/replay/run.py" "$binary" .tmp/shigure-part3
```

最後の引数を省略すると一時ディレクトリに生成し、終了時に削除する。検算に `assert` を使うため Python の最適化は無効にする。各コマンドの終了コードは0を期待する。

- [表5の比較](../../compare_fibers.py)は、判断が割れる観測値の数として、出金額1・2と1・3で12と0、8マスのリズムで1と0を返す。
- [リズム](../../related-work/rhythm.py)は、8マス16列と16マス64列を得て[距離別の表](../../related-work/rhythm.csv)と照合する。16マスの ArchSig の判定は `early refuted` と `late established` になる。
- [12例の実行](run.py)では、末尾に `651 CLI results match` が出る。内訳は入力の固定43回、観測と復元374回、求解183回、合成49回、任意長の検査2回である。反例や解なしを期待する問いも含む。試行回数を独立な標本数や成功率としては使わない。

## 入力と出力の対応

[呼び出しと期待判定](../data/results.csv)の各行は、応答 JSON の相対パス、CLI の引数、期待する判定を記録する。パスの親ディレクトリに各入力の `archsig.workspace`、Atom 定義、Law、ArchMap が生成される。CSV の先頭から順に、同じディレクトリで同じ引数を使えば各コマンドを追える。たとえば `bells/repair/output.json` に対しては、`bells/repair/` で次を実行する。

```bash
/path/to/archsig solve --snapshot before --change flip --optimize scope --full-evidence --no-cache
```

原始データはプログラムで作る仮想の例として入力する。実行ごとの所要時間やパスに依存する出力は固定しない。判定に加えて次の内容を検査する。

| 章・生成元 | 出力ディレクトリ | 期待結果と照合方法 |
|---|---|---|
| 8.2 [札](observations.py) | `cards/wheel` | 288行、144種類の回答。五つの反転要否と同色判定は十分、一枚目の色は不十分。Python で全1,024グラフを比較 |
| 8.3 [時計](observations.py) | `dials` | `counts.csv` の全271設計。故障数を決める設計は順に0、0、8、0、16、24。CLI では両方正常と両方故障の二つの真偽値を組にして件数を区別 |
| 8.4 [二つの時計](observations.py) | `clocks` | `policies.csv` は Python で各初手ごとに選べる二手目の共通部分の大きさと、読みごとの選択肢数の積を記録。7から3で55,296戦略、逆は0。代表戦略は Law で場合分けし、`n3/decoder.csv` を[全21組](../data/clock.csv)と照合。`n4` は四ボタンの固定設計の比較 |
| 8.5 [箱](observations.py) | `box` | ディレクトリ名の A が赤、B が青。62表の階数下限を有理数で計算。`ABABA` と `ABBBA` のみ次元3で復元。復元行列から `model` の操作を生成し、前者で全語成立、後者で最短反例 `ABBBBA` と第一座標2を検査 |
| 9.1 [三枚の影](repairs.py) | `shadows` | 全256配置から各条件の解集合を作り、CLI の候補と比較。三面では空、二面ずつでは単元集合、全面を1とすると二元集合 |
| 9.2〜3 [ベル](repairs.py) | `bells` | `repair` で `evidence.certificates.ariadne` の七つの支持と極小範囲を検査。`stuck` は一角を固定。`one`、`two`、`three` で反転数2、4、8。全反転集合と実際の移行順を Python で検査 |
| 9.4 [旗](repairs.py) | `flags` | `quiet5` と `useless5` は解なし。`skip5` で不一致は左上だけ、`lamp5` では不一致なし。応答の偶奇も比較 |
| 9.5 [ミキサー](repairs.py)・[試聴例](audio.py) | `mixers` | 88問で得た係数を再代入し `gains.json` に保存。整数 PCM の音源を書き戻して読み、出力を全サンプル比較。`demo4.wav` はベル、ベース、笛、最後も加算、最後だけ減算の順。各3秒と無音0.25秒。試聴用の[保存版](../data/demo4.wav)と機種をまたぐ浮動小数点のビット一致は要求しない |
| 9.6 [制約の組分け](repairs.py) | `diagnosis` | `derived_tor1` の組数、検証フラグ、非零の代表と求解結果を[44条件](../data/mixers.csv)で比較 |
| 10.1〜3 [関節](motion.py) | `hinge` | [初期位置と式](hinge/hinge.law)を使用。一次の可否、二次の係数、有限移動後の両方の長さと高さを確認。二次の式は紙上で導出 |
| 10.4、10.7 [双子](motion.py) | `twins` | [表示と要求](twins/star.law)から求めた逆像、八点の一次解、経路の符号の全列挙と求解を照合。別に裏の八点で前向きに動かした[32経路](../data/paths.csv)と二つの観測の判定を確認 |
| 10.5〜6 [仮面](motion.py) | `carousel` | 全ラベル置換のべき根数と `holonomy_h2` の個別持ち上げ、切断、核の位数、計算方法を[49条件](../data/carousel.csv)で照合。`max_enum_points=512`、`max_nonabelian_group_search=1500000`。非可換な核では直接探索 |

再計算に用いた環境は macOS 27.2.1 arm64、rustc 1.92.0、Python 3.14.0 と release ビルド、Python 3.11.5 と debug ビルドである。後者はビルド時に `--release` を外し、`tools/archsig/target/debug/archsig` を使う。同じホスト上で処理系とビルドを替えた照合である。

## 章をまたぐ命題の有限検算

リポジトリのルートで次を実行する。Python 3.11 以上の標準ライブラリを使い、追加のファイルは書き込まない。式の証明は各章にあり、ここではその帰結を小さい入力で検査する。

```bash
python3 -B outreach/paper/shigure/applications/replay/bridges.py
```

[検算プログラム](bridges.py)は終了コード0で次の値を返す。ArchSig の651件にこれらの列挙を加算しない。

| 対象 | 有限検算の方法と期待結果 |
|---|---|
| 定理8.3、系8.4 | 1〜3ボタン。2目盛りから全状態数までの全143,172設計で、件数を決められる設計が存在する目盛り数を照合。最小目盛りは2、6、18、そこでの設計数は1、8、288 |
| 定理8.6 | 件数または位置の異なる状態対ごとに分離できる二手目を求め、集合の共通部分を取る。7から3では48初手に各1,152通り、ほかの295初手と逆順27初手では0通り。位置を決める戦略は両順とも0 |
| 定理9.3 | 二元体の3行4列の全4,096行列。幅0〜4について、極小の台を持つ核の元が張る空間をゼロからの到達集合と比較。全一ビット線形観測でゼロまでの可否の判定条件も比較 |
| 定理9.7 | 写真のパラメータが−3から3の七点で三射影を代入確認。全加算の四音源で−2から2の625注文を一周させ、関係の値、一出力ずつ選んだ修復、二出力ずつの移行を照合 |
| 系9.8、定理10.7 | 入口の金額と履歴の区別を1〜4項目で検査。過去の発生集合に同じ続きを付け、最後の個数で区別できる状態は4、16、64、256。1〜3項目では各金額を1から項目数まで動かし、単一変更の増分対を照合。変更数を限らないときは三進の総額まで全正整数列を並べ替えの違いを除いて調べる |
| 定理10.2 | 高さを2tにして整数計算。補正した左右の残差を12次まで代入検算。一次係数1で二〜四次係数を−2から2とした高さの1〜12乗で最初の非零項を確認 |
| 定理10.6 | 立方体で全頂点の次数が偶数となる辺集合を列挙。辺の符号4,096通りのうち、これらに対する答えは32種類。頂点反転で作れる辺の変化128通りはどれも答えを変えない |
| 10.8節の再集計 | [測定値](../../geth/positions/data/observed.csv)と[修復前の配置](../../geth/positions/data/outcomes.csv)の二項目の行を tag で結合。金額は1と base、Gwei 単位。C、G、V は各桁の1、2、4のビット。各配置で六ビットのいずれかを反転するか変更なしとして前後関係を作る。出力の archived pairs に続く六列は本文の表と同じ順。五種類の金額すべてで表の値を検査する |

観測の十分性を比較する際、現在の配置が既知の条件だけで変更前の配置を観測に含める。次の配置は正解の照合と候補集合の構成に使う。保存値を再利用した一段階の比較であり、実際の移行を Geth で再実行する手続きではない。

## 観測設計と変更幅の追加検算

論文ディレクトリで Python 3.11 以上を使う。二つのスクリプトは標準ライブラリで列挙する。検算に `assert` を使うので最適化は無効にする。

```sh
python3 -B applications/replay/designs.py
python3 -B applications/replay/history.py | diff -u applications/data/history.csv -
```

- [designs.py](designs.py) では定理8.4aの群と金額の候補、8.6節の追加観測、音源の輪の整数条件を調べる。固定した二手目と、初手の値を見て選べる二手目を同じ金額制約で比較する。
- [history.py](history.py) では定理10.8の短い整数関係と三項目の512配置から得る衝突を別々に探す。[結果](../data/history.csv)では、同額を含む金額列を昇順にして重複を除いている。出力の差分が空であることを確認する。
- [実装を動かす測定](../../geth/probes/README.md)と[ArchSig による判定](../../geth/fibers/README.md)は別に行う。
