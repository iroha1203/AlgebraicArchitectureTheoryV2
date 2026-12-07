# 基本反復ループと分担モデル統合

## 1. 単一ワークスペースの標準反復ループ

統一 CLI では、初期観測から修復候補の選択・独立検算・実コード修正後の再検証までを次の型付きハンドル連鎖で一貫して回す。

```sh
# 1. 現状の観測状況と鮮度・欠測を確認
archsig status --freshness

# 2. 設計ルールを検証（欠測があれば exit 2 + missing_slots + handle 発行）
archsig verify --snapshot v0

# 3. 欠測がある場合: 次に確認すべき最小箇所を特定し、ソースを読んで追記
archsig plan-obs --from h_ver_XXXXXX
archsig record --map maps/billing.archmap --snapshot v0 --origin o_llm \
  --mode observed --via llm_candidate --at src/billing.rs:15-22 \
  --set inv1.discount=100

# 4. 修復案・パラメータ変更を探索
archsig solve --change BillingRules.adjust_discount --snapshot v0

# 5. 得られた候補ハンドル詳細を確認し、元 Law 上で独立再検証
archsig show h_sol_YYYYYY#0 --evidence
archsig verify --on h_sol_YYYYYY#0

# 6. 人間が確認して実コードへ反映した後、新スナップショットを記録して差分比較
archsig record --map maps/billing.archmap --snapshot v1 --extends v0 \
  --origin sa_billing --mode observed --via static_analysis \
  --at src/billing.rs:15-22 --set inv1.discount=100
archsig diff v0 v1
```

---

## 2. 分担モデル統合と複数変更合流（`archsig compose`）

複数チームや複数サービスごとに分担観測したスナップショット、あるいは並行する複数 PR の変更案は、`archsig compose` で 1 コマンド統合する。

### 2.1 担当別モデルの全体組立て（`compose --assemble`）

2 担当または 3 担当以上のスナップショットと `correspondence`（必要に応じ `--join` キー）から全体モデルを構成し、全体 Law が成立するか検査する。

```sh
archsig compose --assemble \
  --correspondence OrgRules.link_map,OrgRules.billing_link \
  --snapshots v_order,v_inv,v_billing \
  --join o1.id==i1.oid
```

公開範囲不足で統合できない場合は `visibility_insufficient`（exit `2`）が返るため、`compose --visibility` で最小追加公開項目を求める。

### 2.2 複数 PR の並行変更合流・段階移行（`compose --merge` / `--migrate`）

```sh
# 並行する 2 本（または 3 本以上）の solve ハンドルを合流
archsig compose --merge h_sol_a#0 h_sol_b#0

# 段階移行の同時変更幅・一時橋・状態遷移・最適経路を探索
archsig compose --migrate OrgRules.rollout \
  --correspondence OrgRules.link_map \
  --max-steps 4 --snapshots v_inv
```

- 段階移行では必ず Law の `max_steps` または CLI `--max-steps N` を指定する（未指定の無界探索は `unbounded_search_out_of_scope` exit `2`）。
