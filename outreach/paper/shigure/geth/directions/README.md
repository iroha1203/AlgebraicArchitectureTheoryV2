# 要求の変更と観測の照合

[第7章](../../ja/07-evaluation.md)の Q5 では [62条件](../reuse/profiles.csv)をファイル順に1から数え、各条件について空、C、G、V、CG、CV、GV、CGV の順で調べる。
[比較表](comparisons.csv)の `profile` は条件番号、`trial` は下記の応答の行番号である。`d` は wei、`r,s` は元の倍率1からの変化率。
`mask` は許可範囲、`-` は空集合。各行で次を比較する。

- `old` は以前の「C を含むか、G と V をともに含む」という判定。出金額ゼロでもこの予測をそのまま使う。
- `image` は命題4.8aの三つのゼロ判定。`rank` は独立に、金額を掛けた許可列の行列と右辺を加えた拡大行列の階数を有理数で計算した結果。
- `cli` は ArchSig の `solve --future-req`。基準配置の生成側入口の増分は金額と G の係数の積である。この制約を保存し、両経路の最終増分に要求を課す。入口を従属変数として残すため、空範囲でも CLI の調整変数が一つあり、その変化は0に強制される。再実行側では入口を代入済みとした。
- `binary` は指定範囲内で、目標倍率での残高を実現する二値配置の列挙。空欄は該当なし、`-` は加算なしの配置。比較対象は[実際の到着点](../transitions/data/reach.csv)のうち同じ起点・金額・目標の行。二値の到着点と一次の可否は異なる問いである。

[実行記録](runs.jsonl.gz)は gzip 圧縮した JSON Lines。各行に入力ハッシュ、引数、未加工の標準出力を収めた。`stdout` は JSON としてもう一度読む。
入力は[生成手順](run.py)と同じディレクトリの Atom 定義、Law、ArchMap から復元できる。

| 試行 | 計算と対照 |
|---|---|
| 1〜496 | 42条件と追加20条件。各8範囲。旧判定は最初の336件中70件で外れる。像・階数・一次計算・保存値は全496件で一致。 |
| 497 | [入口の座標を動かせる場合](rank.law)の `solve --optimize scope,cost`。`repair_obs.conservation` の[三項](conservation.csv)を許可列数から求めた値と比較する。`overwrite_pareto` の費用は定理4.9の自由な線形測定数と区別する。 |
| 498〜504 | [整数の編集](int.law)で一項目の値を0〜6に変更。初期の Keep を0、追加を1、削除を負の1とする。全件で整数不等式が適用外となり未決。 |
| 505〜514 | [四つの右辺](read.archmap)で C 単独の可否と具体補正を `plan-obs --check-fibers` で検査する。`v` は事前に計算した差、`c` は定数。後半は可否に加えて「補正値1が必要か」を区別し、不能・補正0・補正1を表す。 |
| 515〜516 | [予備実験](../reproduce.md)の保存入力で静的観測を転記として扱い、整数と分母1の表記だけを替える。 |

再現には Python 3.11 以上と [v0.6.0 のビルド](../reproduce.md)を用いる。実測は macOS arm64、Python 3.14、rustc 1.92.0。実行ファイルの SHA-256 は `e4605c246dc4cadbcdc49bc8fec7719154b9b10a8ee811ed9bc01d2c09888bf9`。
論文のディレクトリで `A` を ArchSig の絶対パスに設定し、次を実行する。

```bash
out=$(mktemp -d)
python3 -B geth/directions/run.py "$A" "$out"
diff -u geth/directions/comparisons.csv "$out/comparisons.csv"
diff -u geth/directions/conservation.csv "$out/conservation.csv"
```

このディレクトリで `python3 -B compare_reach.py` を実行すると、同一条件の重複を除いて起点、許可範囲、目標倍率、額が共通する48条件で、到達先の集合が一致する。Geth で調べた64条件のうち、出金0で生成側だけを二倍にする16条件は元の62条件に含まれない。こちらは[配置からの独立計算](../transitions/check.py)と照合する。
