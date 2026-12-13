# Geth 予備実験の再現手順

[計画と固定版](README.md)・[測定結果](results.md)・[入力の SHA-256](results/inputs.json)

実測環境は macOS 27.2.1 arm64、Go 1.21.0、Python 3.14.0、rustc 1.92.0。
[ArchSig v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0) はリリース済みで、Linux、macOS、Windows 用のバイナリが配布されている。
予備実験では公開タグと同じコミット `cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee` から開発用ビルドを作成して使った。
タグを取得した環境では `git rev-parse 'v0.6.0^{commit}'` で照合できる。実測時の実行ファイルの SHA-256 は
`9284ff33ae1d2fdb81307f042d46120d54aefa3fe59ef8af8063ee1441bdde27`。
ビルド先が変わるとバイナリのハッシュは変わりうる。比較するのは入力、判定、候補、証明書、残高と root である。
実行には Git、Go、Rust、Python、依存パッケージの取得、テストプロセスの一時ポートが必要になる。
Geth はテスト用のメモリ内チェーンを使う。実ネットワークへの取引送信は行わない。

## 1. ソースとビルド

リポジトリのルートから Bash で実行する。作業先は毎回新しいディレクトリにする。

```bash
set -euo pipefail
P="$PWD/outreach/paper/shigure/geth"
mkdir -p .tmp
D=$(mktemp -d "$PWD/.tmp/geth-pilot.XXXXXX")
export GOCACHE="$D/cache" GOMODCACHE="$D/mod" GOMAXPROCS=3
git init -q "$D/source"
git -C "$D/source" fetch --depth=2 https://github.com/ethereum/go-ethereum.git 2a2b0419fb966c54fb86b17bbccea743a45b4d2a
test "$(git -C "$D/source" rev-parse FETCH_HEAD^)" = 2b57a27d9e2865d3a82ab8f57eb1d80e23e1cd3c
mkdir "$D/H" "$D/P"
git -C "$D/source" archive FETCH_HEAD | tar -xf - -C "$D/H"
git -C "$D/source" archive FETCH_HEAD^ | tar -xf - -C "$D/P"
git archive cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee tools/archsig | tar -xf - -C "$D"
(cd "$D/tools/archsig" && cargo build --locked -j 3 --bin archsig)
A="$D/tools/archsig/target/debug/archsig"
"$A" --version
(cd "$D/H" && go list -deps -test ./eth/catalyst ./cmd/evm > ../deps.log)
python3 -B "$P/check_design.py" "$D/H/cmd/evm/testdata/26"
python3 -B "$P/variants.py" "$D"
```

## 2. 表記による差だけを確認する

上記の準備後、この比較には Geth のテスト実行は不要。両方の入力は S の単一出金の実測値を含む。
代表例では `edges` と `assignments` が一致し、`changed_scope` と `scope_cost` が変わる。

```bash
for m in input rational-input; do
  (cd "$D" && "$A" solve --root "$D/S" --schema "$P/withdrawal.atoms" \
    --law "$P/withdrawal.law" --map "$P/results/$m.archmap" \
    --snapshot pilot --change place --optimize scope --full-evidence --no-cache) > "$D/$m.json"
  python3 -c 'import json,sys
for c in json.load(open(sys.argv[1]))["candidates"]:
    p=c["payload"]
    print(p["edges"],p["scope_cost"],p["changed_scope"])' "$D/$m.json"
done
```

## 3. 上流テスト・追加テスト・ArchSig

[上流テストの対照表](results/upstream.csv)で負例にした 6 配置は TestWithdrawals のみの失敗を期待する。
失敗理由は各ログの `api_test.go` の箇所を確認する。

```bash
for v in P H S C G V GV CG CV CGV; do
  rc=0
  (cd "$D/$v" && go test -count=1 -timeout 90s -v \
    -run '^(TestEth2AssembleBlock|TestWithdrawals|TestT8n|TestB11r)$' \
    ./eth/catalyst ./cmd/evm) > "$D/$v.upstream.log" 2>&1 || rc=$?
  case "$v" in
    P|H|C|GV) test "$rc" = 0 ;;
    *) test "$rc" = 1 && grep -q '^--- FAIL: TestWithdrawals ' "$D/$v.upstream.log" || exit 1 ;;
  esac
done
python3 -B "$P/probe.py" "$D"
cp -R "$D/H" "$D/fork"
cp "$P/fork_test.go" "$D/fork/eth/catalyst/"
(cd "$D/fork" && go test -count=1 -timeout 60s -v -run '^TestShigureFork$' ./eth/catalyst) > "$D/fork.log" 2>&1
python3 -B "$P/analyze.py" "$D" "$D/results"
for f in upstream.csv balances.csv literals.csv fork.txt inputs.json; do
  diff -u "$P/results/$f" "$D/results/$f"
done
```

[変種の作成](variants.py)は H のループを抜き出して各位置に配置する。
[計測](probe.py)は同じ版から別のコピーを作り、[追加テスト](probe_test.go)を残高の読取りあり・なしで走らせる。
[移行時刻のテスト](fork_test.go)は H だけで行う。
[集計](analyze.py)はソース上の加算箇所を数え、テストに与えた金額とログの入口残高から入力を生成する。
`observed` は静的な実装箇所、`proposed` は実行観測とテスト入力の転記を含む。
`proof_scope.source_freshness` は未確認で、固定版と入力ファイルのハッシュを別に照合する。

全件の ArchMap と CLI 応答は作業先の `cli/`、`ratios/`、`observations/` に残る。
紙面用には単一出金、空一覧などの代表例と全件の比較表を保存した。
`balances.csv` の一行は一配置・一ケース・一宛先。二宛先の行には同じブロックの root とガス量が繰り返し現れる。
`before` の増分ゼロは旧形式での保存検査であり、有効化後の空一覧とは区別する。
