# n1023: SHIGURE v2 と ArchSig v0.7.0 構想ノート — ソフトウェア進化を計算可能にする

> **AI が一瞬で生み出すのは「1 つの局所解（How）」である。しかし開発が行き詰まるのは、解の全体・残された自由度・変更が波及しない根拠・貼り合わせの障害という「成り立つ理由（Why）」が人間にも AI にも見えなくなった瞬間である。**
> **SHIGURE v1 がソフトウェアの意味と開発サイクルを「ひとつの幾何」で結んだなら、SHIGURE v2 はその数学的射程をさらに押し広げるとともに、ソフトウェア進化・技術的負債・組織の力学（SFT）を丸ごと内部に取り込み、Day 1 のバイブコーディングから Year 10 の社会インフラまでを単一のエンジン ArchSig v0.7.0 で支える。**

このノートは、次世代の理論 **SHIGURE v2** とツール **ArchSig v0.7.0** の全体像を描いた構想ノートである。土台となるのは、公開済みの SHIGURE 論文（[*SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry*](https://arxiv.org/abs/2612.22869)、[リポジトリ原稿](../../outreach/paper/shigure/README.md)）、公式リリース版 [ArchSig v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0)、および同リリース版を用いた三段階の実証——① 4 言語・6 大 OSS の横断実測（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)）、② 6 領域の異分野自由実験と逆輸入検証（[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）、③「技術的負債」の第一原理実測と `tools/archsig` 自身の自己解剖（[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md)）——から得られた到達点と洞察である。

議論は次の三部作で構成されている。

- **第I部（ボトムアップ：HTT × 導来代数幾何による数学の深化と SFT 統合）**：高次トポス理論（HTT）と $`\mathbb{Z}`$ 上の導来代数幾何（DAG）を車の両輪に据え、現行 SHIGURE の「アリアドネ」を凌駕する 3 つの純粋数学フラッグシップ理論——**Ariadne-$`\infty`$（高次・算術導来アリアドネ）**・**Daedalus（Lax 仕様進化と導来ブローアップ逆設計）**・**Janus（開閉 Recollement 双対とシフト・シンプレクティック監査）**——を構築するとともに、更新が止まっていた [SFT（ソフトウェアの場の理論）](../sft/software_field_theory.md)を内部幾何として完全統合して「ソフトウェア進化そのもの」を計算可能にする。
- **第II部（トップダウン：AI 時代の開発現場の課題解決）**：週末 500 行のバイブコーディング、20〜100 並列の AI エージェント・スウォーム、1,000 万行超の大規模エンタープライズ基幹系がそれぞれ抱える生々しい痛みから逆算し、ツールの乗り換えなしで連続成長する開発体験と 8 つの新数学メカニズムを設計する。
- **第III部（アカデミア：ソフトウェア工学と純粋数学における立ち位置）**：過去 50 年の隣接 7 分野との比較を通じて、なぜこの体系が類似研究のほぼ存在しない独自の立ち位置を占めるのかを整理し、古典的な HTT・導来代数幾何の理想化前提が破れる地点から立ち上がる純粋数学の 6 大新規性、工学面での 5 大革新、6 本の論文ポートフォリオと査読突破戦略をまとめる。

構想の柱となる大きな意思決定は次の 2 つである。

1. **SFT をすべて SHIGURE v2 に統合する**：これまで別枠組みだった SFT（仕様変化への追従、技術的負債と硬直化、リファクタリングの投資対効果、段階移行、Conway の法則、開発統治）を、SHIGURE v2 のモジュライ空間上の力学・逆設計としてまとめる。
2. **FieldSig は廃止し、ArchSig v0.7.0 に一本化する**：SFT 計測ツールとして構想されていた FieldSig は作らず、空間の検証・修復・テスト設計から時間方向の進化解析・変更証明書（Proof-Carrying Change: `.pcc`）までを単一バイナリ `archsig` に集約する。

以下では構想段階のアイデアと青写真をフランクにまとめ、各構成や定理の厳密な成立条件・細部の仕様は今後の研究と実装の中で詰めていく。

---

## 1. 出発点：公開済み SHIGURE 論文が示したこと、そして見えた 5 つの壁

### 1.1 SAGA・Rising Sea から SHIGURE 論文までの到達点

代数的アーキテクチャ論（AAT）の研究は、3 本の公開論文を通じて段階的に発展してきた。

1. **[SAGA 論文（arXiv:2608.21458）](https://arxiv.org/abs/2608.21458)**：局所的には正しいのに全体で壊れる現象について、「修復の言葉で測った障害」と「方程式の言葉で測った障害（Čech $`\check{H}^1`$）」が一致することを Lean 4 で機械検証し、42 マイクロサービスの `train-ticket` で 1 セントの丸め不整合を捉えた。
2. **[Rising Sea 論文（arXiv:2609.27638）](https://arxiv.org/abs/2609.27638)**：Atom と Law から相対的なアーキテクチャの幾何、解像度不変性（Atlas）、輸送、比較、局所再構成定理までの純粋数学の基礎を打ち立てた（ツール群への展開構想が [n1021](n1021_unified_tool_suite_rising_sea.md)）。
3. **[SHIGURE 論文（arXiv:2612.22869）](https://arxiv.org/abs/2612.22869) と ArchSig v0.6.0**：AAT にスキーム（量と変形の空間）とスタック（構造と同型の空間）を導入し、設計・テスト設計・検証と修復・仕様変更という開発サイクルの 4 段階と開発者の 9 つの問い（Q1〜Q9）を「ひとつの幾何」の上で計算可能に結んだ（研究課題の棚卸しは [n1022](n1022_archsig_v0_6_0_research_inventory.md)）。

とくに SHIGURE 論文が実証と証明の両面で明らかにした核心は、**「開発の工程をつなぐのは、先の工程が出した個別の『答え』ではなく、その答えを支えた『幾何学的構造』である」** という事実だった。

- **答えは使い回せないが、幾何学的構造は使い回せる**：Ethereum クライアント Geth の出金処理（EIP-4895）で 9 つの問いを追跡した実験では、別工程の計算結果をそのまま流用できたのは 3,870 件中わずか 1 件にとどまり、変更可否の合否判定をそのまま流用すると 336 試行中 70 試行（20.8%）で誤判定した。これに対し、「ここを固定すると直せない」という**不能証拠**（8 件から全 64 通りの変更範囲を再現）や、各変更箇所が要求を動かせる**可動方向の像**（496 / 496 件で再判定一致）を保存しておけば、許可範囲や要求が変わっても解き直さずに正しい判断を導けた。故障注入した Geth 実装でも、修復後の出力一致は 54 / 544 件から **544 / 544 件すべて**に回復した。
- **観測と修復の矢印を逆に引くと、テスト設計が導ける**：「同じ観測値を返す候補すべてに共通の修復が残るか」という条件を逆向きにたどることで、Geth の二経路モデルにおいて「異常件数を常に特定できる出金額列」と「最小費用の編集を指示できる出金額列」が一致し、最小総額が $`n`$ 項目で三進の $`(3^n-1)/2`$ Gwei（共通処理の入口残高を 1 点測れば二進の $`2^n-1`$ Gwei）になることを証明した。16 項目を 1 ブロックにまとめる集約テストにより、Geth のテスト実行時間は初回で **7.56 倍高速化**した。
- **対象を替えると、隠れた前提と高次の構造が浮かび上がる**：論文の第III部でリズム・時計・立方体・音源・二本の棒・メリーゴーラウンド・双子の舞台へと題材を広げて前提を一つずつ外したことで、異常判定と状態復元の分離、事前固定テストに対する**適応テストの優位**（7 目盛り→3 目盛りの順序）、修復と**段階移行**での同時変更幅 $`w`$ の違い、担当間の共有関係式を表す **第一 Tor（$`\mathrm{Tor}_1`$）**、一次変形が二次へ延びない**高次・大域の変形障害**、そして変更履歴を見分ける最小記憶量（$`e-v+1`$ ビット）と変更幅別のテスト総額の跳ね上がり（$`\Theta(n^2) \to \Theta(n^3) \to`$ 指数）が次々に現れ、それらが再び Geth の適応テスト・段階移行・履歴検査へと還元された。

### 1.2 SHIGURE 論文の結論と現場検証から浮かび上がった 5 つのフロンティア

この山頂に立ったことで、SHIGURE 論文自身の「結論と今後の展望」および実在 OSS での実践検証（[n1018](n1018_archsig_practical_validation_retrospective.md)）から、次に突破すべき **5 つの壁** がはっきり見えている。

1. **高次トポス理論（HTT）と算術・導来代数幾何（DAG）への本格展開（SHIGURE 論文「今後の課題」第1項、数学本文 問題6.11・11.19・12.12・21.10）**：
   論文の第9章で担当間の制約の重なりから顔を出した $`\mathrm{Tor}_1`$ や、第10章の二次・大域の変形障害、さらに数学本文が未解決問題として残した非可換・非線形な範囲付き修復全体の生成（問題11.19・12.12）と高次解族の必要情報（問題21.10）は、通常のスキームと 1-スタックの先に広がる構造を指し示している。20〜100 並列の AI エージェントが同時に PR を出す環境では、「2 本ずつなら衝突しないのに 3 本・4 本合わせると標数 $`2`$ や整数 $`\mathbb{Z}`$ 上で壊れる高次干渉」や、非可換な自己同型と 2-アダプタの貼り合わせ、離散コミット圏上の経路依存進化、開世界の部分観測を正面から扱う **高次トポス理論（HTT）と $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の導来代数幾何（DAG）・非可換操作代数** が不可欠になる。
2. **エンジンの局所消去逆転と補助処理の統合（SHIGURE 論文 7.5節・「今後の課題」第2項前半）**：
   論文 7.5節の 64 部分線形系ベンチマークでは、変更箇所だけを解き直す「局所消去」によって再計算行数は 128 行から 2 行に減ったにもかかわらず、分割と合成のオーバーヘッドで総実行時間が **`2639.49 ms` 対 `547.87 ms`（全体一括消去の 4.8 倍遅い逆転）** になった。また、初回観測後の候補絞り込みや適応テスト戦略比較・最小編集選択は外部の補助スクリプトが担っていた。これを単一エンジン内で **`< 1 ms` 級の増分計算**へ引き上げる必要がある。
3. **実コードから ArchMap と Law を立ち上げる負担（SHIGURE 論文「今後の課題」第2項後半・第3項、n1018）**：
   ArchSig v0.6.0 は与えられた `.atoms / .law / .archmap` の範囲で厳密に計算するが、実コードからそれを手作業や素の LLM で作ろうとすると初期負担が重く（Saleor 検証での初期モデリングコスト）、複数 LLM に独立読解させると命名や粒度の揺れで生の一致率が `0.094` まで落ち、さらに AI が係数を `0` に潰した退化モックテストで見かけ上テストを通す問題も起きる。**Law 0 本から段階的に始められ、実コードから自動抽出・正規化・対話的な仕様確定ができる仕組み**が欠かせない。
4. **所有権・副作用・不等式ガード・異種算術・開放系という現実のコード構造**：
   資産の二重消費や借用権限を等式チェック以前に構造で防ぎたい。例外や外部 API 課金を含む分散 Saga の補償漏れ、`if (x > 0)` のような不等式ガード（語長の一様上界が存在しない領域）、二進浮動小数点と十進固定小数点の混在による丸めドリフト、制御不能な外部サービスや他社ベンダーとの `contract` も同じ幾何の上に乗せたい。
5. **単発の仕様変更から「数年間のソフトウェア進化（SFT）」への拡張**：
   SHIGURE 論文は単一の仕様変更（EIP-4895）におけるサイクル循環と履歴・移行の基礎を示したが、現実のソフトウェアは毎週のピボットや何年ものパッチ堆積の中で少しずつ硬直し（技術的負債・硬直化）、いつか変更コストが爆発する。古い時代の語彙のまま止まっていた **SFT（ソフトウェア進化・リファクタリング投資判断・段階移行の切り戻し・Conway の組織整合・AI スウォーム統治）** は、いまの SHIGURE のモジュライ幾何を使えば、外付けの比喩ではなく**計算可能な進化力学**として完全に統合できる。

### 1.3 リリース版 ArchSig v0.6.0 による 6 大 OSS 横断実測から得られた実証的洞察

机上の構想だけで設計を固めるのではなく、公式リリース版 `ArchSig v0.6.0`（同梱 6 SKILL を含む配布アーカイブ）を 4 言語・6 領域の実在 OSS——**Medusa**（TypeScript / EC 会計・割引按分）、**OpenFGA**（Go / ReBAC 認可・マルチテナント）、**RQ**（Python / 非同期ジョブキュー・ハートビートによるリース管理）、**Axum**（Rust / Web フレームワーク・実 Git 連続 6 コミット追従）、**Hono**（TypeScript / ルータ・並列 PR マージ・段階認証移行）、**HashiCorp Raft**（Go / 分散合意・`N=8..128` スケーリング）——に適用して計 200 回超の CLI 実測を行った（全データと再現条件は **[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)**）。

この実測は、まず現行 v0.6.0 の確かな基礎体力を証明した。`1,152` Atom 事実・`639` 不変条件（Raft 128 パッチ）に対しても一括記録・鮮度ロック・検証・影響抽出は **`30〜47 ms`・最大 RSS `37 MiB` 未満** で完結し、さらに **テストが通っている現行 OSS の本番コードから 4 件の実在欠陥・仕様非対称**（① Axum `HEAD` の直近 PR `#3926` における `StripPrefix` と `SetNestedPath` の波括弧アンエスケープ漏れ、② RQ の `os.setpgrp()` 子プロセス未隔離による二重実行と複数キュー `lpop` クラッシュ時の孤児ジョブ消失、③ Medusa の `BigNumber` 有理按分と決済最小単位 `Math.round` の 1 セント破綻および本番の誤差隠蔽ラッパー `pending_difference`・割引順序逆転、④ HashiCorp Raft `installSnapshot` における `commitIndex` 非更新の二相不変条件）を実際に掘り当てた。

同時に、実コードにぶつけて初めて判明した **6 つの決定的な洞察** が、SHIGURE v2 と ArchSig v0.7.0 の設計を机上案から一段鋭く鍛え直した。

1. **`< 1 ms` 化のボトルネックはソルバの「前段」にあった（パッチ局所疎 IR と影響範囲スライス）**：
   Raft `N = 128` パッチで末尾 1 パッチだけを更新した実験では、部分グラフキャッシュの **`254 / 255`（`99.6%`）がヒット**したにもかかわらず、実行時間は **`1,010.4 ms`（Cold `987.8 ms` に対し高速化 `0%`）** だった。主な原因はキャッシュ参照の**前**に全 `639` 不変条件×全変数を単一多項式環へ一括変換するフロントエンド（$`\sim O(N^{3.6})`$）と、貪欲消去が作る深さ `100` の一本道に近い細長い木（caterpillar tree）にあった。同様に `solve --optimize`（`u64` 64 ビット上限爆発・`21.2 秒`）、`plan-obs`（`chevalley` 56 倍膨張）、3 並列 `compose --merge` でも「対象外変数の事前スライス欠如」が共通の律速になっており、**セパレータ上の導来順像複体 $`\mathcal{C}^*_T`$ による前段スライスとパッチ局所疎 IR** が Nice 木 Schur 補元の必須前提であることが確定した。
2. **現行 v0.6.0 をすり抜けた「5 つの健全性・AI 退化修正の穴」**：
   実測の敵対的検証により、① **`archsig.lock` が `*.law` をハッシュ固定しておらず `--locked` 下で Law 弱体化が素通りする盲点**、② `verify` は止めるのに **`diff` が `complete` 網羅検査を飛ばして合格（`invariant_fixed`）を返す不整合**、③ `try-catch` で `when` ガード該当組を `0` 件化する握り潰しやゼロ埋めモックを `diff` が「修正完了」と誤報する問題、④ **`compose --merge` が 4 並列 4 次干渉（`p1*p2*p3*p4 == 0 mod 2`）を Artin 次数 3 打ち切りで偽合格させるバグ**、⑤ **`compose --migrate` が並走中の状態蓄積による切り戻し破綻（`PutPut` 不成立）を素通りさせる盲点**（および `compose --assemble` の無言分裂）が実証された。`.pcc` 小カーネルと `diff --audit-patch` は装飾ではなく最優先の防壁になる。
3. **LLM 意味読解を主入力とする設計の威力実証と、`plan-obs` による読解範囲の `0.42%` への圧縮**：
   今回 4 つの OSS から静的解析では決して取れない複数ファイル横断の意味論バグ（Medusa で約 7 割を占めた丸め・按分意味論、RQ のプロセス隔離とリース、Axum のエスケープ非対称、Raft の二相不変条件）を検出できたことで、**本体に言語パーサを持たず LLM コード読解を主入力とする ArchSig の基本設計**があらためて実証された。さらに RQ（`12,364` 行）において `plan-obs --interpretation --adaptive` が、LLM と人間が追加で読むべき範囲を **わずか `52` 行（全体の `0.42%`）** へ絞り込めることを示した。言語非依存の計算核を守ったまま、VOI によるピンポイント読解誘導と SKILL 経由の既存静的解析ハブ取り込みを組み合わせるのが有効な路線になる。
4. **100 並列 AI スウォームを阻む 3 つの実務障壁（作用射の合成・局所ハンドル・分割 `.archmap`）**：
   Hono での並列 `git worktree` 実験により、① `solve` ハンドルが作用（`+1`）を捨てて終点値（`:= 2`）だけを保存するため **2 本の独立な `+1` PR が `1+1+1=3` ではなく `2` に潰れて予算超過を見逃す現象**、② 1 本マージして `v2 extends v1` を追記した瞬間にグローバル `ir_digest` 変化で残り全 PR ハンドルが **`stale_handle`（`exit 65`）で即座に失効する $`O(N^2)`$ 再求解連鎖**、③ 別ファイルを触っていても単一 `.archmap` の末尾追記で **100% 発生する Git 衝突と多親ダイヤモンド継承の不在** が浮き彫りになった。
5. **実 Git コミット進化で見えた「ファイル削除時の参照不整合」と「変化する仕様 $`\pi: \mathcal{M} \to \mathcal{L}`$」**：
   Axum の連続 6 コミット追従では、`lock --relocate` が純粋な行ずれ **`22 / 22` 件（`100%`）** を無編集修復し `diff --impact` が最大 **12 倍**（アンカー粒度なら平均 **4.3 倍**）影響範囲を圧縮した一方、① ファイル削除・移動コミット（`#3819`）で過去スナップショットのグローバル `origin` が `MissingFile` となって現行スナップショットの `--locked` 検証までブロックする問題と、② 意図的な破壊的仕様変更（`#3981` `nest` 末尾 `/` 拒否）で単一 `.law` が過去スナップショットを遡及破壊する現象が確認され、**スナップショット到達可能ロックと版付き Law ファイバー束縛**の必要性が裏付けられた。
6. **不等式ガードの `1.77 倍` モデル二重管理の負担と、トレース復元のトロピカル領域**：
   RQ で `when retries_left > 0` を入れた途端に `tla export` の 12 障壁（複数エンティティ・未使用 `Ref`/`Option`・`match`/`let` 拒否）に当たり **フラット化別モデルの二重管理（`+77%` 行数増）** が発生したこと、また Raft の `max(term, rpc_term)` や過半数クォーラム階段関数で古典 Hankel 階数が DFA 過学習・SNF ねじれ `[1, 2, 10]`・階数 $`\infty`$ 発散を起こしたことから、**`verify --all-words` 内の高速有理 Farkas/SOS 帰納・ランキング検査、多エンティティ直接 TLA+ 出力、およびトロピカル $`(\max,+)`$・閾値分割 Hankel 核** が中核要件として加わった。

### 1.4 異分野の自由発想実験（手品・探偵・ゲーム・折り紙・錬金術・対位法）からの逆輸入洞察

ArchSig が特定のプログラミング言語や AST パーサに依存しないからこそ、SHIGURE 論文の第6章（テスト設計）や第III部と同様に、一度ソフトウェアという枠を外して **6 つの異分野（カード手品と擬態・3 対 1 共謀探偵ミステリ・ゲーム詰み防止とパズル設計・折り紙と浮遊テンセグリティ・錬金術触媒と生態系サイフォン・非可換テストプローブとバッハ対位法）** で自由に構造を極限まで振ってみる実験を行った（全定理と CLI 実測は **[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)**）。

ソフトウェアの慣習を外したことで、実在 OSS の調査（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)）だけでは見えなかった **7 つの新しい定理・逆輸入メカニズムと 3 つのエンジン未対応ギャップ** が浮かび上がった。

1. **双対数ジェット（`--dual-probe`）による「2 分割 PR における未起動の潜在依存経路」の事前検出**：`0` 初期化された未起動のシフト経路だけを先に組み込む分割 PR #1 は、全無限語長の具体的な実行（`verify --all-words`）を 100% 通過するが、双対数環 $`\mathbb{Q}[\varepsilon]/(\varepsilon^2)`$ 上の `--dual-probe` は起動トリガーが存在しない段階で潜在影響経路とホップ数を即座に反証した。「なぜ点集合 $`V(I)`$ ではなくスキームなのか」の決定的な実演であり、`diff --tangent-diff`（余接影響範囲の差分）へ直結する。
2. **「堅牢な多層防御」と「脆い DRY 違反」を分ける 4 類型の代数基準（テンセグリティ・ミウラ折り双対）**：現行 v0.6.0 は `coker_jz_dim = s > 0`（$`\mathrm{Tor}_1 \neq 0`$）を見ると 0 次 Fitting $`F_0 = 0`$ だけから一律に非平滑・重複警告を出すが、実際には $`s`$ 次 Fitting 小行列式 $`F_s(\mathrm{coker} J_z)`$ が局所可逆で仕様進化方向がヤコビ余核双対と直交（$`J_t(\mathcal{D}_{\mathrm{req}}) \subseteq \Omega^\perp`$）していれば複式簿記やコード生成＋実行時検査のような**健全な多層防御**として滑らかに進化し、さらに 2 次障害形式（Connelly の応力エネルギーに対応）が静かなデータ破損を次数 $`\nu = 2`$ で阻止することが判明した。
3. **デッドロック検査が見逃す「到達不能化（詰み / Softlock）」の 2 段 `safe_scheme` 非有界判定（$`\mathrm{AG}\,\mathrm{EF}`$）**：ゼルダ「水の神殿」の詰みや SaaS 課金袋小路は操作自体は可能なため（出次数 $`\ge 1`$）デッドロック検査を素通りするが、`goal == 0` に対する引き戻しイデアルの**単位イデアル二分法（$`1 \in I_{c, m_0}`$ が目標到達可能領域、$`1 \notin I_{c, m_0}`$ が到達不能な閉部分スキーム）** を 2 段回すことで、非有界語長の目標到達可能性維持（`verify --all-words --reach-forever`）を純代数的に証明・最小修復できる。
4. **一時資源（再生触媒）の最小必要数 $`k^*`$・有向カット幅ギャップと、ペトリネット・サイフォンの枯渇防止ガード**：前後の収支がゼロの再生資源（一時移行ブリッジ・コネクションプール）が `changed_scope` から消えて $`k < k^*`$ で途中デッドロックする現象と、v0.6.0 `compose --migrate` で無向 `named_bridges` と有向 `after` 順序が分離していたエンジンギャップを特定した。さらに静的 `verify --on` 合格の最小コスト修復 3 件すべてが 4 手で自己補充プール（サイフォン $`\Sigma`$）を枯渇させる逆説に対し、Farkas 双対の線形 **サイフォン閾値保護条件（$`\Psi \ge \alpha_0 q`$）** が全 19 候補を 19 / 19 誤判定ゼロで分離した（`solve --siphon-safe`）。
5. **「SHIGURE 第6章・非可換編」—— 単一整数出力からの自由モノイド復元と入力総和の 177,879 倍圧縮**：加算プローブ（$`m=1`$、入力総和 $`(3^n-1)/2`$）をアフィン変換 $`f_i(x) = m x + b_i`$ に拡張すると、臨界倍率 $`m = n - 1`$（固定順）および $`m = n`$（未知実行順・リトライ競合を含む自由モノイド全域）で必要入力総和が二次下界 $`1 + \binom{n}{2}`$ へ相転移し（$`n=16`$ で `21,523,360 → 121`）、計装ゼロ・単一の出力整数から「キュー再送競合 `1→2→1`」と「局所二重呼び出し `1→1→2`」の異なる修復を自動分離できた（`plan-obs --synthesize-probe`）。
6. **3 対 1 の相関クラスタに対する独立な決定論的検証器 $`\mathfrak{M}^*`$ の同点解消定理と、漏洩 `0.000` bit の原因特定**：相関クラスタ割引 $`\sum_{i=1}^c \frac{1}{c} = 1`$ 単独では単独の基準情報源と $`1 = 1`$ の同点になるため $`\ge 1`$ 個の独立な決定論的検証器 $`\mathfrak{M}^*`$ が情報理論的に不可欠であること、最適適応問い合わせの初手が全最適静的問い合わせ集合から外れる逆転、および外部テナント／非公開パラメータの情報を **`0.000` bit** も漏らさずに原因候補だけを特定する等濃度 torsor ファイバー構成（`plan-obs --privacy-preserving`）が得られた。
7. **自己双対プロトコル（バッハ卓上カノン）の対合ねじれ・急激な硬直化・前段 COI スライス補完**：1 つの定義を順逆両端から読む自己双対構造（Serde / 双方向ルータレンズ / P2P 同時接続）における `mod 2` ねじれ、不動点反転による修復コスト $`1 \to L`$ 全面改修ジャンプ、非交差編集間の鏡像マージ衝突を実証し、あわせて `diff --target` と異種環混在 `compose --merge` における前段 COI スライス漏れを `Core 0` の修正対象に追加した。

### 1.5 「技術的負債」の第一原理実測と `tools/archsig` 自身の自己解剖から得られた洞察

さらに第 3 ラウンドとして、本研究の最大の柱である **「SFT（時間進化・技術的負債・リファクタリング投資対効果）の完全統合」** を裏付けるため、外生パラメータを一切置かずに技術的負債の誕生・経路依存・波及・途中停滞・AI 時代の見えにくい劣化・そして **`tools/archsig`（26.7 万行 Rust）自身の技術的負債** を計 700 回超の CLI 検証で実測した（全定理と測定データは **[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md)**）。ここから、30 年来の比喩や経験則にとどまっていた技術的負債の議論を計算科学へ変える **6 つの決定的実証** が得られた。

1. **外生関数ゼロの内生追加コスト・$`\mathbb{Z}`$-ねじれの累積・双有理解消による予算内修復の回復と閉形式 $`K^*`$ の一致**：12 ターンの連続機能追加において、直結 $`p_t\times q_t`$ 構造はアリアドネの極小不能範囲を $`1 \to 36`$ へ増殖させ、端数受け皿なき整数分割の積み重ねが SNF ねじれを **`1 → 2 → 6 → 12 → 60`** へ押し上げて **`$1.00`（`100` セント）の通常決済すら `mod 9` 障害で破綻（整数有効率 `1.67%`）** させた。予算上限 $`b=2`$ モジュール下では `T4` で全 `70 / 70` スコープが予算内では修復不能な領域に入ったが、公開インターフェース上の意味を保つ（$`\Delta\Phi_{\mathrm{ext}}=0`$）中間ハブへの**双有理ブローアップが不能証拠の最小横断数を $`p_t \to 1`$ に減少させる**ために再び予算内で修復可能となり、二次閉形式が予測した損益分岐 **`K* = 3` 機能（累積コスト `2.54x` 削減）** が実測と誤差ゼロで一致した。
2. **「全コミット Law 適合・毎回最小コスト」でも生まれる 3 種の経路依存負債**：セパレータに内部自由度（`torsor_dim > 0`）がある限り、① `A→B` と `B→A` が同じ最終 `.law` の別ファイバー点へ移動してマージ時に無言の二重課金を起こし（セパレータの自由度を `torsor_dim = 0` に確定させれば曲率 $`\mathcal{F}_\nabla \equiv 0`$ に平坦化）、② 2 者間 CI を `3/3` 全通過する 3 本の PR がリリース合流で `200%` の緊急改修を起こし（SFT 定理 16.2 実証）、③ **一時キャンペーンを `.law` から 100% 削除しフラグを `0` に戻した後にも内部配線の偏り（ヒステリシス $`\mathcal{H}_\gamma \neq 0`$）が残って 0 次 Fitting 退化軌跡（`rank_jz: 1 → 0`）へ到達し、次機能の `5.0x` コスト増加を引き起こす**ことが実証された。
3. **追加外部コストがゼロの葉モジュール負債（$`K^* = +\infty`$）と波及の大きいセパレータ漏洩負債の分離 —— 実在 OSS で静的リンタ順位が 180 度逆転**：セパレータで分離され単模 SNF を満たす葉モジュール内部の複雑さは外部変更に対し恒等的に追加コスト $`\Delta c_{\mathrm{ext}}(q) = 0`$（$`K^* = +\infty`$：リファクタリングすると純損失）であることを証明し、Medusa と Axum の実コードでも **Axum の 991 行マクロファイルや Medusa の `CC=26` 関数が `Priority 0（放置）`、14〜15 行 `CC=2` のセパレータ漏洩・回避ラッパーが `Priority 1（即修正）`** と静的リンタを 180 度逆転させた。さらに上流バグを下流ラッパーで回避すると、上流の根本修正時に下流が不整合を起こし総コストが **`2.25x`（`9 > 4`）** に膨らむ「下流個別補正の逆説」を実証した。
4. **リファクタリングの移行時コスト上昇障壁と `v1 + v2 + v3` の 3 世代混在破綻（`21.0x` コスト増加）**：最適順序でも移行途中の並走同期負荷でコストが `24 → 30 → 12` と一旦上がる障壁が存在し、毎期単調改善（$`\Delta C \le 0`$）を求める近視眼方針は端の 2 個だけで**双方向の局所極小**に留まって未着手より `+83%` 悪化する。さらに未完の `v1+v2` の上に `v3` を重ねて止まった 3 世代混在では、1 機能の変更コストが **完了 `v3` の `21.0x`（未着手 `v1` の `3.5x`）** に達し、`torsor_dim = 0` の完全な硬直化と世代混在による進行不能状態に陥ることが確認された。
5. **テスト全件通過・Linter 満点のまま進行する AI 時代の見えにくい技術的負債 3 類型**：① 余次元 4 の退化モック部分スキーム $`V(I_{\mathrm{deg}})`$ 上で 5 コミット潜伏し修復コストを `1 → 5` に肥大させる**モック隠蔽負債**（導来余接階数検査で `c2` 即時捕捉）、② **過剰な抽象化（Speculative Generality）の上界不等式 $`\Delta E + \Delta G \le k`$**（AI が足した 5 層の Strategy/DTO が可解要求次元の増分 $`\Delta E = 0`$ のままファイバー方向の内部自由度 $`\Delta G = +5`$ と `plan-obs` 監査コスト `4.0x` だけを増やす過剰設計と、$`\Delta E > 0`$ の有効な分割との分離）、③ チケットごとの無統制な AI 防御アサーション 5 本が現行 `verify` 合格のまま可解要求空間を `4 → 3 → 2 → 1 → 0` 次元へ完全凍結させる現象（多層防御の直交性検査なら `4/4` 次元温存）を定式化・実証した。
6. **`ArchSig v0.6.0` による `tools/archsig`（26.7 万行 Rust）自身の自己解剖 —— 新規内部バグ 6 件の発見と `Core 0` 厳密損益分岐 `K* = 5`・6 PR 改善計画**：`plan-obs` で未観測 112 スロットを 22 個（全体の **`0.83%`＝2,228 行**）に絞って `tools/archsig` 自身を監査した。その結果、$`7 \times 10`$ 個別変換行列（49 配線＋21 箇所の未接続ギャップ）に起因する **未報告の内部バグ 6 件**——`NEW-1` 複数引数 `Owned` 部分評価クラッシュ、`NEW-2` `assemble` 親子消失による偽 `established`、`NEW-3` `triage` の `complete` 漏れ偽 `established`、`NEW-4` 3+ `merge` 候補に対する `verify --on` 空オーバーレイ偽合格、`NEW-5` `solve --optimize` の単項表現係数上限 `<= 16` と `plan-obs` の `Data` 脱落、`NEW-6` `migrate` の `phase`/`step` 別名による $`T^N`$ 爆発——を新発見し、全件を実機再現した。さらに `ArchSig` 自身が、`Core 0` ハブ導入（導入費用 28 モジュール辺）の厳密損益分岐 **`K* = 5` 機能（`112/23`）** と最小一時ブリッジ滞在の **6-PR 無退行移行スケジュール** を導出した。

---

## 2. 第I部：SHIGURE v2 の数学構想 —— 高次トポス × 導来代数幾何の統合と SFT の内部化

### 2.1 概念の寄せ集めにしないための「HTT × DAG の $`3 \times 2`$ 骨格」と 7 つの数学的同一性

やりたいことをただ並べるとバラバラな機能の寄せ集めになってしまうが、SHIGURE v2 で狙う拡張は、**大域の貼り合わせを司る高次トポス理論（Higher Topos Theory: HTT）** と **局所の特異点・高次干渉・整数算術を司る $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$（$`\mathbb{Z}`$ 上の単体的可換環の圏を弱同値で局所化した $`\infty`$-圏、すなわち animated 可換環の $`\infty`$-圏）上の導来代数幾何（Derived Algebraic Geometry: DAG）** という車の両輪によって、1 つの有機的な体系に束ねられる。

とくに SHIGURE v1 において「SAGA」と「アリアドネ（Ariadne）」が理論の中軸を担ったように、SHIGURE v2 の純粋数学的な背骨は、HTT（大域 $`\infty`$-トポス側）と DAG（局所導来・算術側）が $`3 \times 2`$ で噛み合う **3 大フラッグシップ定理群** からなる。本ノートではこれらを明確な数学的定義とともに、**Ariadne-$`\infty`$（高次・算術導来アリアドネ）**、**Daedalus（ダイダロス：印付き二重圏の Lax 仕様進化と導来ブローアップ）**、**Janus（ヤヌス：開閉 Recollement 双対とシフト・シンプレクティック監査）** と呼ぶ。

```mermaid
flowchart TD
  subgraph Base["土台: SHIGURE v1 (現行数学本文 第1〜24章 + SHIGURE論文)"]
    V1["Atom / Law ・ 複製/テンソル実現 ・ 商1-スタック [X/G]\n2方向Descent ・ 1-切断アリアドネと三項保存則 ・ 観測十分性 ・ 有限Hankel復元"]
  end

  subgraph Pillars["中核骨格: HTT (大域∞-トポス) × DAG (局所 Ani(CAlg_Z) 導来・算術幾何) の 3×2 フラッグシップ理論"]
    P1["I. Ariadne-∞ (高次・算術導来アリアドネ)\n[HTT] 印付きKan引き戻し・Peiffer 2-アリアドネ・Postnikov (n+2)項保存則\n[DAG] 導来余接4項保存則・SNF単因子による問い合わせ数増加 (+r_tor)・穿孔k-立方体干渉 o_k"]
    P2["II. Daedalus (Lax仕様進化と導来ブローアップ)\n[HTT] 印付き二重圏のLax関手・離散曲率 F_∇・撤去後ヒステリシス H_γ\n[DAG] Khan-Rydh/Kempf導来ブローアップによる最小横断数の減少 (K*)・余接上界 ΔE+ΔG≦k"]
    P3["III. Janus (開閉Recollement双対とシフト・シンプレクティック監査)\n[HTT] 開世界の三値判定・焦点商 Q*_F ↔ セパレータ導来順像 C*_T (SNF H^2)・情報流 H^1_∞(N_l)\n[DAG] PTVV (-1)-シフト臨界軌跡の二次形式 Q_ω (4類型)・退化成分の導来余接ファイバー H^-1(Li*L)"]
  end

  subgraph Layers["計算可能な4つのドメイン展開層 (ArchSig v0.7.0 直結)"]
    L1["第1層: 非可換操作表現 Rep_n(A)・King θ-安定性\nC_2ホモトピー不動点・半環/トロピカルHankelと m=n アフィン配置"]
    L2["第2層: 分数権限余代数・線形資産群・Sagaホロノミー\n冪零保持の構文的有理SOS・対数モノイドスキーム (サイフォン Σ・最小初期資源数 k*)・Weil制限 A_min"]
    L3["第3層: Core 0 セパレータCOIスライス・トロピカル扇・1ms未満 Nice木Schur\n離散Arakelov高さ h_Ar・Idem(W^-1 C) 読解正規化・辞書式VOI・Macaulay-Fliess"]
    L4["第4層: SFT完全統合 — 観測同値 R_slack 局所化可逆移行・L世代混在の障害次元公式\n二複体Conway制限核と独立検証器 M*・5段依存GAT (.pcc 小カーネル)"]
  end

  V1 --> P1
  V1 --> P2
  V1 --> P3
  P1 --> L1
  P1 --> L3
  P2 --> L2
  P2 --> L4
  P3 --> L3
  P3 --> L4
```

| 統一の軸 | 一見バラバラに見える開発現象 | 裏にある単一の数学的実体（HTT × DAG） |
| --- | --- | --- |
| **1. 空間と範囲降下の統一** | 高次マージ干渉、非可換アダプタ、二重消費を禁じる線形資産、自己双対プロトコル、マルチテナント隔離 | $`\mathrm{dAff}_{\mathbb{Z}}`$ 上の fppf $`\infty`$-トポスにおける**構造相対・導来表現 $`\infty`$-スタック**（Postnikov 切断 $`\tau_{\le 2}`$＝Peiffer 交叉加群、$`C_2`$-ホモトピー不動点 $`\mathcal{M}^{hC_2}`$、候補閉包上の **Kan ファイブレーション印付き引き戻し**） |
| **2. 曲率とホロノミーの統一** | 仕様変更 `A→B` と `B→A` の順序手戻り、一時施策削除後の残留ヒステリシス、分散 Saga 補償漏れ、並行競合 | 印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の **Lax 2-関手における 2-単体障害 $`\sigma_{f,g}`$** と経路平行輸送の 2-cell 残差（離散曲率 $`\mathcal{F}_\nabla`$、撤去後ヒステリシス $`\mathcal{H}_{f,r}`$、$`I_{\mathrm{Hol}}`$、Foata 交換子） |
| **3. 開世界・文脈・漏洩の統一** | Law 0 本からの段階導入、`complete` 漏れ偽合格の遮断、人間の焦点平面図と AI 最小文脈、複数出力の突合漏洩 | アーキテクチャ $`\infty`$-トポスの **開・閉 Recollement（$`j_!\dashv j^*\dashv \mathbf{R}j_*`$、$`i^*\dashv i_*\dashv i^!`$）** が生む Fracture 引き戻し正方形、極小セパレータ上の導来順像複体 $`i_T^*\mathbf{R}j_{\mathrm{ext},*}`$（SNF ねじれ保持）、および出力・秘密保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 接続写像 $`\partial_{\mathrm{leak}}`$ |
| **4. 不等式・資源・縮約の統一** | 不等式ガード、非有界の到達不能化（Softlock）、ペトリネット・サイフォン枯渇と一時資源の最小必要数 $`k^*`$、`< 1 ms` 局所更新 | 冪零ジェットを保つ**構文的有理 SOS**、対数／モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ の不変な座標閉部分スキームと Farkas バリア、およびトロピカル多面体扇＋平衡 Nice 木分解上の右辺分離 Schur 補元 |
| **5. 特異点・負債・表示変換の統一** | 技術的負債のコスト増大、健全な多層防御と悪性 DRY・定数アサーション凍結の分離、ゼロ乗算モックの検出、抽象層導入の投資対効果 | 相対余接複体 $`\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{L}}`$ と **PTVV $`(-1)`$-シフト・シンプレクティック臨界軌跡**（除算を含まない Hasse–Schmidt 二次形式 $`Q_\omega`$、退化成分の導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$、**Kempf / Khan–Rydh 導来ブローアップによる最小横断数の減少と $`K^*`$**、余接推移三角 $`\Delta E+\Delta G\le k`$） |
| **6. 順問題と逆問題の統一** | LLM 読解の 1 対 2 分割揺れ吸収、少数例・履歴からの Law 獲得、外部ベンダーの最弱受入 `contract` | 内部矢印局所化の **高次冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$**、点とイデアルの **Macaulay–Fliess 双対**、および環境射に沿う代数幾何の **Weil 制限 $`\Pi_{E/X}`$** |
| **7. 全証明書の統一コンテナ** | マージアダプタ、有理 SOS バリア、影響範囲ゼロ証明、退化修正監査 | **5 段依存一般化代数理論（GAT）$`\mathbb{G}_{\mathrm{PCC}}`$** の閉項（`.pcc` 証明書：重い探索ソルバと、数ミリ秒で検算する小カーネルの分離） |

---

### 2.2 純粋数学としての 3 大フラッグシップ理論 —— Ariadne-$`\infty`$・Daedalus・Janus

「Lurie の HTT や Toën–Vezzosi の DAG という既知の巨大理論をソフトウェアに当てはめただけではないか？」という問いに対し、SHIGURE v2 は明確に **No** と答える。古典的な高次トポス理論と導来代数幾何は、① 変更範囲の凍結がない無制限の局所可縮性、② 標数 $`0`$ の体または代数閉体、③ 連続可逆または groupoid ファイバーの基底移動と双有理不変量のみへの着目、④ 閉世界の比較写像——という理想化前提の上に築かれている。変更範囲制限 $`S \subseteq \mathsf{E}`$・整数 $`\mathbb{Z}`$ と標数 $`2`$・離散的な非可逆コミット・開世界の部分観測という現実の条件を入れた瞬間にこれらの前提が具体的な有限反例で破れ、その破綻点から次の **3 つの新しい純粋数学定理群** が立ち上がる（全設定・定義・不可能性命題・完全証明・有限具体例および `Formal/SHIGURE/` 形式化設計を独立の純粋数学設計ノートとしてまとめたものは [n1027: SHIGURE v2 の純粋数学基礎](n1027_shigure_v2_mathematical_foundations.md) を参照）。

#### I. 高次・算術導来アリアドネ（Ariadne-$`\infty`$）—— 範囲相対 $`\infty`$-降下・問い合わせ保存則・穿孔 $`k`$-立方体干渉
SHIGURE v1 のアリアドネ（数学本文 第11章・第21章 定理21.17）を、高次 groupoid・非可換交叉加群・$`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の導来スタックへ引き上げ、未解決だった **問題11.19（非可換・非線形アリアドネ）**・**問題12.12（高次持ち上げ比較と可換帰着）**・**問題21.10（高次解族の最適な問い合わせ数）** を同時に解決する定理群を **Ariadne-$`\infty`$** と定義する。

1. **範囲制限下での通常の $`\infty`$-層降下の破綻と、候補閉包上の印付き Kan 引き戻し定理**：
   - *古典 HTT が壊れる反例*：閉部分表示の有限 site $`\mathrm{Cl}(K)`$ 上で、全候補の変更を許す無制限修復スタック $`X \mapsto \mathscr{R}_{\mathsf{E}}^{(n)}(X, P_X)`$（$`P_X := P \cap X`$）は $`\infty`$-層降下を満たす。ところが許可範囲 $`S \subsetneq \mathsf{E}`$ を課した途端、引き戻し部分前層 $`C_{S\cap X}^{1-r}(X) = (d_X^{1-r})^{-1}(C_{S\cap X}^{2-r}(X))`$（$`r \ge 1`$）は $`K`$ 内の開星近傍 $`\mathrm{st}_K(W)`$ に依存して制限の右完全性を失う。その結果、辺を持たない重なり頂点 $`W = U_1 \cap U_2 = \{w\}`$ 上の通常のホモトピー引き戻しは、$`r`$-次係数群 $`\Pi_r`$ に対して
     ```math
     * \times^h_{B^r \Pi_r} * \;\simeq\; \Omega(B^r \Pi_r) \;\simeq\; B^{r-1}\Pi_r \;\neq\; *
     ```
     を計算してしまい、$`r=1`$ では**実在しない見かけ上の大域修復同型類（$`\pi_0 = \Pi_1`$）** を、$`r \ge 2`$ では**次数が 1 段下がった見かけ上の高次自己同型群（$`\pi_{r-1} = \Pi_r`$）** を生じさせる（数学本文 例11.15 の高次化）。
   - *主定理（全 $`2^{\lvert\mathsf{E}\rvert}`$ 範囲一括の印付き $`\infty`$-降下）*：次数 $`1,\dots,n`$ の全候補セルが生成する最小の閉部分表示（**候補閉包**）を $`\overline{\mathsf{E}} := \mathrm{cl}(\bigcup_{r=1}^n \mathsf{E}_r) \subseteq K`$ と置く。$`\overline{\mathsf{E}}`$ と固定部分 $`P`$ がともに閉部分表示であるため、$`\overline{\mathsf{E}}`$ 上の任意のゲージ変換は外部セル $`K \setminus \overline{\mathsf{E}}`$ の面・高次アダプタを共変更新しながら単位元延長でき、制限射 $`\mathrm{res}_{\overline{\mathsf{E}}}: \mathscr{R}_{\mathsf{E}}^{(n)}(K, P) \twoheadrightarrow \mathscr{R}_{\mathsf{E}}^{(n)}(\overline{\mathsf{E}}, P \cap \overline{\mathsf{E}})`$ は（$`\overline{\mathsf{E}}`$ が面を 1 枚も含まない場合であっても）常に **Kan ファイブレーション**になる。
     したがって $`(n+1)`$-セルまでを覆う任意の有限閉被覆 $`\mathcal{U} = \{U_i\}`$（被覆神経を $`N(\mathcal{U})`$, 各単体 $`\alpha \in N(\mathcal{U})`$ 上の交差を $`U_\alpha`$ とする）に対し、各 $`U_i`$ で局所印付きフレーム $`M_i := W_i \cup (\overline{\mathsf{E}} \cap U_i)`$ 外の可縮セル対を強変形レトラクトで消去（内部核ホモトピーファイバー $`N_i^\infty`$ を保持）した**範囲に依存しない単一の局所表現 $`\mathcal{I}_i^\infty \xrightarrow{\sim} \mathscr{R}_{\mathsf{E}}^{(n)}(U_i, P_i)`$** を一度だけ構成すれば、**すべての許可範囲 $`S \subseteq \mathsf{E}`$（全 $`2^{\lvert\mathsf{E}\rvert}`$ 通り）に対して同時に**ホモトピー引き戻し同値
     ```math
     \mathscr{R}_S^{(n)}(K, P) \;\xrightarrow{\;\sim\;}\; \Bigl(\varprojlim_{\alpha \in N(\mathcal{U})}^{\!h} \mathcal{I}_\alpha^\infty\Bigr) \;\times^h_{\;\mathscr{R}_{\mathsf{E}}^{(n)}(\overline{\mathsf{E}},\, P \cap \overline{\mathsf{E}})}\; \mathscr{R}_S^{(n)}(\overline{\mathsf{E}},\, P \cap \overline{\mathsf{E}})
     ```
     が成立する（Kan ファイブレーションの右固有性により、厳密引き戻しがそのままホモトピー引き戻しを与える）。
2. **非可換 Peiffer 2-アリアドネと Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則**：
   - *非可換 2-groupoid 修復の分類（問題11.19・12.12 の解決）*：各頂点に Whitehead 交叉加群 $`\mathbf{G}_v = (\partial_v: H_v \to G_v, \triangleright)`$ を置き、強い opcartesian 基準辺と核を中心化する各 2-面 $`f`$ の指定比較射 $`u_f`$ から非可換右交叉輸送 $`T_{vw}(h) = T_w(h)\cdot\rho_w^G(T_v(h))`$ と修正欠陥 $`\delta_f^h = T_{\ell_f}(h)\delta_f T_{r_f}(h)^{-1}`$ を構成する。このとき opcartesian 因子分解の一意性から非可換共役関係 $`\rho_{\ell_f}^G = \mathrm{Ad}_{\delta_f}\circ\rho_{r_f}^G`$ が自動成立し、始点 1-ゲージ $`b_{s(f)}`$ が厳密に相殺して $`\delta_f^{\tilde{h}} = b_{t(f)}\delta_f^h b_{t(f)}^{-1}`$ となる。
     1-補正 $`h`$ が修復 2-groupoid $`\mathscr{R}_S^{(2)}(K,P)`$ へ持ち上がる必要十分条件は、① 一次非可換商で $`\overline{\delta_f^h} = 1 \in \mathrm{coker}(\partial_{t(f)})`$（禁止面では $`\delta_f^h = 1`$）となり、かつ ② 局所 2-アダプタ $`\eta_f \in H_{t(f)}`$ の 3-セル Peiffer ホロノミーが定める**中心可換核 $`\Pi_2 = \ker\partial \subseteq Z(H)`$ 係数の線形 Postnikov $`k`$-不変量 $`\mathfrak{k}_{2,S}([h]) \in H^3_{S_2}(K, P; \Pi_2^h)`$** が消えることである。とくに $`1 \to \Pi_2 \to H \xrightarrow{\partial} G \to 1`$ が中心拡大で全候補面が開いていれば、非可換群 $`G`$ 上の修復可否は単一の線形可換コホモロジー $`H^3(K,P;\Pi_2)`$ へ無損失帰着する。
   - *手計算できる非可換有限検証例*：位数 8 の非可換二面体群 $`D_4 = \langle r,s \mid r^4=s^2=1, srs=r^{-1}\rangle`$ 上の交叉加群 $`\mathbb{Z}/4\mathbb{Z} = \langle\tilde{r}\rangle \xrightarrow{\partial} D_4`$（$`\partial(\tilde{r}) = r^2 \in Z(D_4)`$、$`r\triangleright\tilde{r}=\tilde{r}`$、$`s\triangleright\tilde{r}=\tilde{r}^{-1}`$；核 $`\Pi_2 = \{1,\tilde{r}^2\} \cong \mathbb{Z}/2\mathbb{Z}`$）を考える。凍結された非可換操作対の交換子欠陥 $`\delta_f = [s,r] = r^2 \neq 1`$ は 1-切断アリアドネでは修復不能と判定されるが、2-アダプタ $`\eta_f = \tilde{r}`$ によって解消される。さらに反転 $`s`$ をまたぐ並列書換え 3-セルでは、1-切断商 $`D_4/\{1,r^2\} \cong \mathbb{F}_2^2`$ に射影すると消えてしまう補償偶奇のずれが $`\mathcal{O}_g(1,\tilde{r}) = (s\triangleright\tilde{r})\tilde{r}^{-1} = \tilde{r}^2 \neq 1 \in \Pi_2`$ として正確に捕捉される。
   - *Postnikov $`(n+2)`$ 項保存則と同型類次元の逆転現象*：体 $`k`$ 上の有限次元 $`n`$-切断 Dold–Kan 修復複体 $`\mathcal{T}_S^\bullet \subseteq \mathcal{T}_{\mathsf{E}}^\bullet`$（次数 $`-(n-1) \le q \le 2`$、$`\mathcal{T}_S^2 = \mathcal{T}_{\mathsf{E}}^2`$、可解基準点 $`\delta_0 \in \mathrm{im}\,D_S^1`$）において、未知欠陥 $`\delta + \delta_0 \in \mathrm{im}\,D_{\mathsf{E}}^1`$ 上の全線形汎関数評価を許すとき、範囲 $`S`$ の修復可否を決める最適な最悪時問い合わせ数 $`m_{\mathrm{dec}}(S)`$ と全ホモトピー群 $`\pi_k(\mathscr{R}_S^{(n)}, x_0) \cong H^{1-k}(\mathcal{T}_S^\bullet)`$ は次の厳密保存則を満たす（有限アーベル複体では対応する位数乗積等式が成立）：
     ```math
     m_{\mathrm{dec}}(S) \;+\; \sum_{k=0}^{n} (-1)^k \Bigl(\dim_k \pi_k\bigl(\mathscr{R}_{\mathsf{E}}^{(n)}\bigr) - \dim_k \pi_k\bigl(\mathscr{R}_S^{(n)}\bigr)\Bigr) \;=\; \sum_{r=0}^{n} (-1)^r \dim_k\bigl(\mathcal{T}_{\mathsf{E}}^{1-r} / \mathcal{T}_S^{1-r}\bigr).
     ```
     $`n=1`$（定理21.17）では常に $`\Delta\dim\pi_0 \ge 0`$ であったのに対し、**$`n \ge 2`$ で辺上の 2-ゲージを凍結すると 2-アダプタ間の同型同一視が切れて同型類次元がかえって増える逆転（$`\Delta\dim\pi_0 < 0`$）が起こり得る**が、上式はその負の変化と最小問い合わせ数 $`m_{\mathrm{dec}}(S)`$ を厳密に釣り合わせる。また 2 段 Postnikov 族では、1 段目同型類が一意または中心拡大で $`\Pi_2`$-作用が自明なとき適応的問い合わせ数が $`m_{\mathrm{adapt}}(S) \le m_{\mathrm{num}}^{(1)}(S) + \max_{[h]} m_{\mathrm{dec}}^{(2)}(S;[h])`$（一般には $`\sum_{[h]\in\pi_0}`$）で抑えられ、静的問い合わせ下界を厳密に下回る。
3. **$`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の導来余接 4 項保存則・SNF 単因子による問い合わせ数増加・穿孔 $`k`$-立方体マージ障害 $`\mathfrak{o}_k`$**：
   - *導来スタックの特異点における 4 項補償則*：局所チャート側で範囲制限導来実現スタック $`\mathbb{R}\mathcal{M}_S = [\mathbb{R}X_S / G_S] \to \mathcal{L}`$ の点 $`x`$ における相対接複体 $`\mathbb{T}_{S,x} = [\mathfrak{g}_{S,x} \to T_x(U_S/\mathcal{L}) \to V_x]`$（次数 $`[-1,1]`$、Postnikov 塔の無限小接 Dold–Kan 双対、$`\mathfrak{g}_{S,x} \subseteq \mathfrak{g}_{\mathsf{E},x}`$ は範囲保存部分 Lie 代数）を取ると、任意の基礎環 $`R`$ 上で標準 4 項完全列が成立し、体上では保存等式
     ```math
     \underbrace{\dim_k(\mathfrak{g}_{\mathsf{E},x}/\mathfrak{g}_{S,x})}_{\Delta g_S(x)\text{：減少する群軌道次元}} \;+\; \underbrace{\bigl(\dim_k H^0(\mathbb{T}_{\mathsf{E},x}) - \dim_k H^0(\mathbb{T}_{S,x})\bigr)}_{\Delta t_S(x)\text{：減少する接修復自由度}} \;+\; \underbrace{m_{\mathrm{dec}}^{\mathrm{der}}(S,x)}_{\Delta o_S(x)\text{：}\mathrm{Ext}^1\text{増加＝最小問い合わせ数}} \;=\; N_{\mathrm{froz}}(S)
     ```
     が成り立つ。特に全体 $`\mathbb{R}\mathcal{M}_{\mathsf{E}}`$ が滑らかな点で範囲凍結 $`S`$ が非横断接線特異点 $`x_{\mathrm{sing}}`$ を生じさせ、見かけの接修復次元 $`\dim H^0(\mathbb{T}_{S,x})`$ が $`+r_S`$ 増加すると、オイラー標数 $`\chi(\mathbb{T}_{S,x})`$ の不変性により導来障害 $`\dim H^1(\mathbb{T}_{S,x}) = \dim\mathrm{Ext}^1(\mathbb{L}_{S,x}, k)`$ と**修復可否判定に不可欠な最小問い合わせ数 $`m_{\mathrm{dec}}^{\mathrm{der}}(S, x_{\mathrm{sing}})`$ がともに正確に $`+r_S`$ だけ増加する**。
   - *整数 $`\mathbb{Z}`$ 上の SNF 単因子による最小問い合わせ数増加定理*：$`R = \mathbb{Z}`$ 上で相対範囲障害群が Smith 標準形分解
     ```math
     \mathcal{K}^1_S(x) := \frac{\mathrm{im}_{\mathbb{Z}}(J_{\mathsf{E},x})}{\mathrm{im}_{\mathbb{Z}}(J_{S,x})} \;\cong\; \mathbb{Z}^{m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}}(S,x)} \;\oplus\; \bigoplus_{j=1}^{r_{\mathrm{tor}}(S,x)} \mathbb{Z} / d_j\mathbb{Z} \qquad (1 < d_1 \mid d_2 \mid \cdots \mid d_{r_{\mathrm{tor}}})
     ```
     を持つとする。未知欠陥が非有界自由格子 $`E_{\mathbb{Z}} = \mathrm{im}_{\mathbb{Z}}(J_{\mathsf{E},x})`$ 全体を動くとき、$`\mathbb{Z}[\varepsilon]/(\varepsilon^2)`$（または整数アフィン）修復可否を判定する任意の適応的 $`\mathbb{Z}`$-線形および巡回剰余 $`\mathbb{Z}/M\mathbb{Z}`$ 問い合わせの最適な最悪時問い合わせ数は、**非単元 SNF 単因子の本数 $`r_{\mathrm{tor}}(S,x)`$** だけ厳密に増加する：
     ```math
     m_{\mathrm{dec},\mathbb{Z}}^{\mathrm{der}}(S,x) \;=\; m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}}(S,x) \;+\; r_{\mathrm{tor}}(S,x).
     ```
     証明の核心は明快である。深さ $`k`$ の適応決定木で全応答 $`0`$ の受理枝が定める核 $`K \subseteq \mathbb{Z}^q`$（$`0 \in \Lambda_S`$ より $`K \subseteq \Lambda_S`$）をとると、商 $`\mathbb{Z}^q/K`$ は高々 $`k`$ 個の巡回群の直和の部分群ゆえ高々 $`k`$ 元生成である。
     したがって最小単因子を割る素数 $`p \mid d_1`$（単因子整除性より全 $`d_j`$ を割る）での右完全関手 $`-\otimes_{\mathbb{Z}}\mathbb{F}_p`$ を全射 $`\mathbb{Z}^q/K \twoheadrightarrow \mathbb{Z}^q/\Lambda_S = \mathcal{K}^1_S(x)`$ に施せば $`k \ge \dim_{\mathbb{F}_p}((\mathbb{Z}^q/K)\otimes_{\mathbb{Z}}\mathbb{F}_p) \ge \dim_{\mathbb{F}_p}(\mathcal{K}^1_S(x)\otimes_{\mathbb{Z}}\mathbb{F}_p) = m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}`$ が直ちに従う（たとえば $`2\mathbb{Z}\oplus 3\mathbb{Z} \subset \mathbb{Z}^2`$ は SNF 単因子 $`(1,6)`$ ゆえ $`r_{\mathrm{tor}}=1`$ で単一問い合わせ $`3v_1 - 2v_2 \pmod 6`$ で決まるが、$`2\mathbb{Z}\oplus 6\mathbb{Z}`$ は単因子 $`(2,6)`$ ゆえ $`r_{\mathrm{tor}}=2`$ となり 2 回の問い合わせが不可欠となる）。
   - *穿孔 $`k`$-立方体平方零塔による除算を含まない $`k`$-並列マージ障害 $`\mathfrak{o}_k`$*：多重平方零環 $`R_k = R[\varepsilon_1,\dots,\varepsilon_k]/(\varepsilon_1^2,\dots,\varepsilon_k^2)`$ では $`k \ge 4`$ のときイデアル $`\bigoplus_{\lvert J\rvert\ge 2} R\varepsilon_J`$ 自体は $`(\varepsilon_1\varepsilon_2)(\varepsilon_3\varepsilon_4) = \varepsilon_{1234} \neq 0`$ となって平方零にならない。そこで $`R_k`$ を次数別の平方零塔に分解し、穿孔 $`k`$-立方体ホーン充填の最終段 $`R_k \twoheadrightarrow R_k^\partial := R_k/(\varepsilon_1\cdots\varepsilon_k)`$（核 $`I_{\mathrm{top}}^{(k)} = R\cdot\varepsilon_1\cdots\varepsilon_k`$ は添加イデアルとの積 $`\mathfrak{m}_{R_k}\cdot I_{\mathrm{top}}^{(k)} = 0`$ を満たす平方零拡大）を取る。すると $`(k-1)`$ 本以下の全部分マージが整合する持ち上げ $`a_{\le k-1}: A \to R_k^\partial`$ に対し、$`1/r!`$ の除算を一切含まない非順序集合分割 $`\Pi_{\ge 2}([k])`$ 上の偏極差分和として表示独立な障害類
     ```math
     \mathfrak{o}_k(a_{\le k-1}) \;\in\; \mathrm{Ext}^1_A\bigl(\mathbb{L}_{A/R},\; A \otimes_R I_{\mathrm{top}}^{(k)}\bigr)
     ```
     （Brantner–Mathew 分割 Lie 代数の有限計算可能な立方体断面）が厳密に定まり、$`\mathbb{Z}`$ や $`\mathbb{F}_2`$ 上の 4 並列 4 次干渉（[n1024 §3.5](n1024_archsig_v0_6_0_oss_empirical_insights.md) の Hono `p1*p2*p3*p4 == 0 mod 2`）を高速部分集合畳み込み $`O(k^2 2^k)`$ で漏れなく捕捉・最小グルーアダプタ合成する。

---

#### II. Daedalus（ダイダロス）—— 印付き二重圏の $`(\infty,2)`$-Lax 仕様進化と導来ブローアップによる表示変換
単一仕様下の修復の全体を扱うアリアドネに対し、**「なぜ仕様変更の順序や施策撤去の往復だけで 0 次 Fitting 特異点や予算内での修復不能状態に至るのか」を離散 $`(\infty,2)`$-圏論で解明し、さらに「公開セパレータ上の意味を保ったまま高次元へ持ち上げて密結合そのものを解消する表示変換」を与える計算体系** を **Daedalus（ダイダロス）** と定義する。

1. **印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の Lax 2-関手と離散曲率・撤去後ヒステリシス**：
   - *groupoid ファイバーにおける曲率消滅と二重圏による解決*：変化する仕様の小圏 $`\mathcal{L}`$ 上でステップ最小コスト追従 $`f_!(x_0) = \mathrm{argmin}_{x_1\in\mathcal{M}_{\ell_1}} c_f(x_0, x_1)`$ を考えるとき、もしファイバーを実現 groupoid $`\mathcal{M}_\ell`$（垂直射がすべて同型）のまま局所共デカルト・ファイブレーションに載せると、自己同型群が自明な離散整数ファイバー上では $`(g\circ f)_!(x_0) = g_!(f_!(x_0))`$ が強制されて曲率が恒等的にゼロに消えてしまう。正しくは、原子仕様遷移が生成する自由経路圏 $`F(\mathcal{L}_1)`$ 上の厳密共デカルト接続から、合成仕様圏 $`\mathcal{L}`$ 上の **印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$**（水平射＝最小コスト仕様追従、印付き可逆垂直射＝1-ゲージ同値、**非可逆垂直セル＝同一仕様ファイバー内の非ゲージ変位 $`\delta: y \rightsquigarrow y'`$**）へ降りる Lax 構成を取る。すると各 2-単体 $`\ell_0 \xrightarrow{f} \ell_1 \xrightarrow{g} \ell_2`$ 上の**非自明な垂直 Lax 障害 2-セル**
     ```math
     \sigma_{f,g}(x_0): \; g_!\bigl(f_!(x_0)\bigr) \;\Longrightarrow\; (g \circ f)_!(x_0)
     ```
     の 3 つの特殊化として、① 可換仕様正方形 $`\square_{A,B}`$ 上の**離散ブランチ順序曲率 $`\mathcal{F}_\nabla(\square_{A,B})`$**、② 一時施策の導入・完全撤去レトラクション $`r\circ f = \mathrm{id}_{\ell_0}`$ 上の**撤去後ヒステリシス $`\mathcal{H}_{f,r}(x_0) = \sigma_{f,r}(x_0)`$**、③ 旧系操作語モノイドに関する観測同値関係 $`R_{\mathrm{obs}}`$ に属する射の類 $`W_{\mathrm{obs}}`$ でファイバー局所化した $`\mathbb{D}(\mathcal{M}/\mathcal{L})[W_{\mathrm{obs}}^{-1}]`$ における **`PutPut` 公理を仮定しない段階移行の切り戻し可逆性** が単一の対象に統合される。
   - *手計算できる離散有理閉形式・$`\mathbb{Z}`$ 二重課金・撤去後の Fitting 退化・O'Neill 極限の一致*：双線形 Law $`(1+t_1)u + z - t_2 = 0`$（初期点 $`(0,0)`$、編集コスト $`\Delta u^2 + \Delta z^2`$）に対し、**任意の有限離散コミット幅 $`\Delta t = (a, b)`$** で 2 経路の最小コスト追従を合成すると、離散経路順序曲率は厳密な有理閉形式
     ```math
     \mathcal{F}_{\nabla_{\min}}(\square_{a,b})(0,0) \;=\; x_{A\to B} - x_{B\to A} \;=\; \frac{a b}{2\bigl(1 + (1+a)^2\bigr)} \begin{pmatrix} 1 \\ -(1 + a) \end{pmatrix}
     ```
     を与える。ここに離散整数コミット $`(a,b) = (1, 10)`$ を代入すると全ステップが厳密な整数最小解 $`x_{A\to B} = (4, 2) \in \mathbb{Z}^2`$ と $`x_{B\to A} = (3, 4) \in \mathbb{Z}^2`$（ドリフト $`(1, -2) \neq 0`$）を取り、担当者別ファイルマージ $`(u,z)=(4,4)`$ で $`2\cdot 4 + 4 = 12 \neq 10`$ の無言の過剰課金が起きる。さらに期間限定施策 $`\ell_1 = (1,10)`$ を導入して $`(4,2)`$ へ移った後に施策を `.law` から **100% 削除**して $`\ell_0 = (0,0)`$（$`u+z=0`$）へ最小コスト復帰すると $`r_!(f_!(0,0)) = (1, -1) \neq (0,0)`$ の非零ヒステリシスが残り、次期機能で補助 Law $`(u-1)w = t_3`$ が入った瞬間に `rank_jz: 1 → 0` の **0 次 Fitting 退化軌跡（特異点）へ到達**する（[n1026 §2.2](n1026_archsig_v0_6_0_technical_debt_first_principles.md) の実証現象の純粋数学的証明）。そして連続極限 $`(a,b) \to (0,0)`$ を取れば $`\lim \mathcal{F}_{\nabla_{\min}} / (ab) = \frac{1}{4}(1, -1)`$ となり、滑らかなリーマン沈め込みの O'Neill 微分曲率（1966）を極限として正確に回復する。
   - *計量普遍平坦性とセパレータ分離条件の必要十分同値定理*：有効仕様次元 $`\dim\mathcal{L}_{\mathrm{eff}} \ge 2`$ かつ $`\mathbb{Z}`$ 上のセパレータ分解 $`K = U \cup_{\Sigma_{\mathrm{sep}}} V`$ において、任意の強凸編集計量に対して無調整・順序独立・整数破綻なしに合流（$`\mathcal{F}_\nabla \equiv 0, \mathcal{H} \equiv 0`$）するための必要十分条件は、有効セパレータ実現が **0-切断（$`\pi_{\ge 1} = 0`$）・相対接空間零（セパレータ上の `torsor_dim = 0`）・単一連結成分であり、かつ内部消去行列の Smith 標準形が単模（全非零単因子 $`d_j = 1`$）** であることである。
2. **$`\mathbb{Z}`$ 上の Khan–Rydh / Kempf 導来ブローアップによる最小横断数の減少と、余接推移完全三角 $`\Delta E + \Delta G \le k`$**：
   - *なぜ古典ブローアップでは不十分で導来拡張 Rees / Kempf 解消が要るか（厳密反例）*：整数環上の非正則結合 $`X = \mathrm{Spec}\,A,\ A = \mathbb{Z}[x,y]/(2x - y^2)`$ を中心 $`Z = V(x,y)`$ で古典ブローアップ $`\mathrm{Bl}_Z^{\mathrm{cl}}(X) = \mathrm{Proj}(\bigoplus_{d\ge 0} I_Z^d)`$ すると、$`\mathbb{Z} \to \mathbb{F}_2`$ 還元後の原点ファイバーは $`\mathbb{P}^1_{\mathbb{F}_2}`$（**Krull 次元 1**）になるのに対し、先に $`\mathbb{F}_2`$ へ還元した $`\mathbb{F}_2[x,y]/(y^2)`$ の古典ブローアップのファイバーは $`\mathrm{Proj}(\mathbb{F}_2[T_1,T_2]/(T_2^2))`$（**Krull 次元 0**）となって基底変換可換性が崩れる。これに対し **Khan–Rydh（2018）の拡張 Rees 代数 $`\mathcal{R}^{\mathrm{ext}}_{Z^{\mathrm{der}}/X}`$ による導来ブローアップ**は、素点還元 $`\mathbb{Z} \to \mathbb{F}_\ell`$ や多重平方零プローブを含む全基底変換と厳密に可換になる。
     さらに $`p`$ 個の呼び出し側と $`q`$ 個の処理側の階数 $`\le r`$ 行列式スキーム $`X_{p,q,\le r}`$ に対し、階数 $`r`$ の中間インターフェース対象 $`I`$ を導入して処理側 `contract` を片側最大階数のフレームに取った商（$`\mathrm{GL}_{r,\mathbb{Z}}`$ 自由作用）は、普遍階数 $`r`$ 部分束 $`\mathcal{S}_r \subset \mathcal{O}_{\mathrm{Gr}(r,q)}^{\oplus q}`$ を用いた $`\mathbb{Z}`$ 上至るところ滑らかな固有双有理 **Kempf Grassmann ベクトル束解消**
     ```math
     \pi_{\mathrm{Kempf}}: \; \widetilde{X}_{p,q,r} = \mathrm{Tot}\Bigl(\mathcal{S}_r^{\oplus p} \longrightarrow \mathrm{Gr}(r, q)_{\mathbb{Z}}\Bigr) \;\longrightarrow\; X_{p,q,\le r}, \qquad \mathbf{R}\pi_{\mathrm{Kempf},*}\mathcal{O}_{\widetilde{X}_{p,q,r}} \;\xrightarrow{\;\sim\;}\; \mathcal{O}_{X_{p,q,\le r}}
     ```
     と同型になる（$`r=1`$ のとき $`\mathcal{S}_1 = \mathcal{O}_{\mathbb{P}^{q-1}}(-1)`$ であり、例外ファイバー $`\mathbb{P}^{q-1}`$ 上の 1 点を選ぶ操作が中間 `contract` 固定に 1 対 1 対応する）。
   - *構造層の導来順像保存と不能証拠の最小横断数の減少（閉形式 $`K^*`$）*：外部公開セパレータ上の正則関数関係の保存（$`\Delta\Phi_{\mathrm{ext}} = 0`$）は導来順像同値 $`\mathbf{R}\pi_*\mathcal{O} \simeq \mathcal{O}`$ という**双有理不変性**で決まるのに対し、不能証拠の支持ハイパーグラフ $`\mathcal{H}_o`$ は**セル表示と余接複体の組 $`(\mathcal{U}, \mathbb{L})`$ に依存し双有理不変ではない**。このため $`\pi_{\mathrm{Kempf}}`$ は公開セパレータ上の意味を一切変えずに余接複体の Tor 振幅を $`[0,0]`$ とし、不能証拠の支持ハイパーグラフの最小横断数を $`p \to 1`$（全終点一斉変更では $`pq \to p+q`$）へ減少させて許容変更幅 $`1 \le b < p`$ のもとでの修復を可能にする。ここから導入費用 $`C_{\mathrm{init}}`$ とステップ費用減少量 $`\Delta c_k = \Delta c_0 + \gamma k`$ に対する損益分岐回数の閉形式 $`K^* = \bigl\lceil(-B + \sqrt{B^2 + 4AC_{\mathrm{init}}})/(2A)\bigr\rceil`$（$`A=\gamma/2,\ B=\Delta c_0+\gamma/2`$；[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md) の $`K^*=3`$ および `Core 0` の $`K^* = \lceil 112/23 \rceil = 5`$）が導かれる。
   - *余接推移完全三角による抽象化投資対効果の上界不等式 $`\Delta E + \Delta G \le k`$*：一方、状態分割やラッパー追加のように前商の正味仮想次元を $`k > 0`$ 個増やす準正則拡張 $`i: \mathcal{M} \hookrightarrow \widetilde{\mathcal{M}}`$ に対しては、相対余接複体の推移完全三角 $`\mathbf{L}i^*\mathbb{L}_{\widetilde{\mathcal{M}}/\mathcal{L}} \to \mathbb{L}_{\mathcal{M}/\mathcal{L}} \to \mathbb{L}_{\mathcal{M}/\widetilde{\mathcal{M}}} \xrightarrow{+1}`$ から、可解要求次元の増分 $`\Delta E`$・導来障害解消数 $`\Delta O`$・ファイバー方向の内部自由度の増分 $`\Delta G`$・有効新規対称次元 $`d_G^{\mathrm{eff}} \ge 0`$ の間に上界不等式
     ```math
     \Delta E \ge 0, \qquad \Delta G \ge 0, \qquad \Delta E + \Delta G \;\le\; \Delta O + \Delta G \;=\; k - d_G^{\mathrm{eff}} \;\le\; k
     ```
     が成立する。既存表現への滑らかな射影を経由するだけの過剰なラッパー（$`\widetilde{F} = F\circ\rho`$）では全 Artin 次数で **$`\Delta E = 0, \Delta G = +k`$（表現力が増えない過剰な一般化）** となる一方、要求変更を阻んでいた $`H^1(\mathbb{T}_{\mathcal{M}/\mathcal{L}})`$ の障害類を横断的に解消する分割だけが **$`\Delta E > 0, \Delta G = 0`$** を達成する。

---

#### III. ヤヌス開閉双対とシフト・シンプレクティック監査（Janus）—— 開世界 Recollement・情報流・多層防御・退化モック検出
素朴な点集合テストでは捉えられない「開世界の未観測領域」「単独では安全だが突き合わせると漏れる機密」「健全な多層防御と定数固定式による硬直化・ゼロ乗算モックの違い」を、双方向のホモロジー完全列で特徴づける定理群を **Janus（ヤヌス）** と定義する。

1. **観測・空間の開閉 Recollement と、セパレータ導来順像 $`H^2`$-ねじれとしての SNF 合同・Giraud–Lurie 情報流完全列**：
   アーキテクチャ $`\infty`$-トポス $`\mathcal{X}`$（および安定加群圏 $`\mathbf{Mod}_{\mathbb{Z}}(\mathcal{X})`$）における開・閉 Recollement（Artin–Grothendieck–Verdier / Lurie *HA* §A.8：$`j_!\dashv j^*\dashv \mathbf{R}j_*,\ i^*\dashv i_*\dashv i^!`$）の **Fracture ホモトピー引き戻し正方形**を 2 つの軸に適用する。
   - *観測・未観測の開閉 Recollement $`(\mathcal{U}_{\mathrm{obs}}, \mathcal{Z}_{\mathrm{unobs}})`$ と段階的な Law 導入における三値判定*：観測済み開部分トポス $`j_{\mathrm{obs}}: \mathcal{U}_{\mathrm{obs}} \hookrightarrow \mathcal{X}`$ と未観測閉補空間 $`i_{\mathrm{unobs}}: \mathcal{Z}_{\mathrm{unobs}} \hookrightarrow \mathcal{X}`$ において、具体的な違反例（`refuted`）と双対鎖余層上の局所不能証拠は、左随伴 $`j_{\mathrm{obs},!}`$ の単射性・余単位射によって任意の開世界拡大へ無条件に保存される。一方、対象ファイバー $`F`$ 上での観測済み成立 $`(\mathbf{R}j_{\mathrm{obs},*}j_{\mathrm{obs}}^*\mathcal{S}_{\mathrm{sat}})|_F`$ が大域成立（`established`）を保証するための**必要十分条件**は、Fracture 正方形の未観測閉因子が可縮（$`\mathcal{Z}_{\mathrm{unobs}} \cap F = \varnothing`$、すなわち **`complete` 網羅宣言**）となることである（`complete` 欠落時に合格を返していた v0.6.0 `diff` / `triage` の不備は非可縮な閉補因子の脱落として数学的に解消される）。
   - *空間的 Alexandrov Recollement $`(U_{\mathrm{ext}}, T)`$ による $`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対と SNF ねじれの復元*：セル複体の Alexandrov 空間 $`\lvert K\rvert_{\mathrm{Alex}}`$ 上で担当閉領域 $`i_T: T \hookrightarrow \lvert K\rvert_{\mathrm{Alex}}`$ と外部開補空間 $`j_{\mathrm{ext}}: U_{\mathrm{ext}} \hookrightarrow \lvert K\rvert_{\mathrm{Alex}}`$ を取ると、外部制約複体 $`\mathcal{K}_{\mathrm{ext}}`$ の制限導来順像複体 $`\mathcal{C}^*_T := i_T^* \mathbf{R}j_{\mathrm{ext},*} \mathcal{K}_{\mathrm{ext}}`$ の茎は内部 $`T \setminus \Sigma_\partial`$ で恒等的に消えて**極小セパレータ $`\Sigma_\partial`$ 上に自動局在**する。そしてその 2 次コホモロジー
     ```math
     H^2\bigl(i_T^* \mathbf{R}j_{\mathrm{ext},*} \mathcal{K}_{\mathrm{ext}}\bigr) \;\cong\; \mathbb{Z}^r \;\oplus\; \bigoplus_{k=1}^{s} \mathbb{Z} / d_k \mathbb{Z} \qquad (d_1 \mid \cdots \mid d_s)
     ```
     の **$`\mathrm{Ext}^1_{\mathbb{Z}}`$ ねじれ成分こそが、古典的 Zariski 多項式消去 $`(x - 2z)\mathbb{Z}[x,z] \cap \mathbb{Z}[x] = (0)`$ が $`\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) = 0`$ のために落としていた整数偶奇・Smith 標準形剰余合同条件（$`x \equiv 0 \pmod{d_k}`$）そのもの** である。これと双対に、焦点 $`F`$ 外の背景連結成分を単一頂点へ縮約する商射 $`p_F`$ に沿う Leray 導来順像 $`\mathcal{Q}^*_F := \mathbf{R}p_{F*}\mathcal{F}`$ は $`\mathbf{R}\Gamma(\mathcal{X},\mathcal{F}) \simeq \mathbf{R}\Gamma(\mathcal{X}_F, \mathcal{Q}^*_F)`$ により焦点の全コホモロジーと $`\mathbb{Z}`$-ねじれを無損失で保存したまま Nice 木上の FPT 線形時間 DP で平面図（$`K_4`$ 超過時は余単体的 Mayer–Vietoris 最小ツアー）へ縮約する。
   - *出力・秘密保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 情報流完全列*：出力被覆 $`\mathcal{U} = \{U_i\}`$ 上で公開出力を変えない変換群層 $`\mathscr{K}_\ell`$ から「各単体では出力変化ゼロへ持ち上げ可能な（Safe Alone）」局所持ち上げ可能変位層 $`\mathscr{H}_\ell^{\mathrm{loc}} := \mathrm{im}^{\mathrm{sh}}(\tilde{\pi}_H)`$ への有効全射 $`\pi_H: \mathscr{K}_\ell \twoheadrightarrow \mathscr{H}_\ell^{\mathrm{loc}}`$ を取り、そのホモトピーファイバー（公開出力も秘密もともに不変に保つ**出力・秘密保存核の群スタック**）を $`\mathscr{N}_\ell := \mathrm{hofib}(\pi_H)`$ と置く。例えば $`\mathbb{F}_2`$ ワンタイムパッド（$`o_1 = r,\ o_2 = h \oplus r`$）では出力保存層単体のコホモロジーは $`\check{H}^1(\mathcal{U}; \mathcal{K}_\ell) = 0`$ となって集約漏洩を見逃すが、Giraud–Lurie の非可換コホモロジー接続写像
     ```math
     \partial_{\mathrm{leak}}: \; \Gamma(\mathcal{X},\, \mathscr{H}_\ell^{\mathrm{loc}}) \;\longrightarrow\; H^1_\infty(\mathcal{X};\, \mathscr{N}_\ell) := \pi_0\Gamma(\mathcal{X},\, B\mathscr{N}_\ell)
     ```
     は $`\partial_{\mathrm{leak}}(1) = [1] \neq 0 \in \check{H}^1(\mathcal{U}; \mathcal{N}_\ell) \cong \mathbb{F}_2`$ として複数出力の突合漏洩（Leaky Together）を必要十分に捕捉し、アリアドネ双対から極小サニタイザ位置を全列挙する。さらに標数 $`2`$ では $`\lvert\mathbb{F}_2\rvert = 2 < m`$ の Vandermonde 非可逆性により Zariski 位相で不成立となる $`(t,m)`$-閾値秘密分散（$`2 \le t \le m-1`$）が**有限エタール拡大 $`\mathbb{F}_{2^d}/\mathbb{F}_2`$（$`2^d > m`$）上の Weil 制限・ねじれ降下**として実現され、外部の非公開パラメータ上で**等濃度 torsor ファイバー**を保つシンドローム射が Shannon 相互情報量 **`0.000` bit** の非公開情報を漏らさない原因特定を与える。
2. **PTVV $`(-1)`$-シフト・シンプレクティック導来臨界軌跡の Hasse–Schmidt 二次精錬と、退化成分の導来余接引き戻し定理**：
   - *標数不問の 2 次障害形式と冗長系の 4 類型分類*：任意の基礎環 $`R`$（$`\mathbb{Z}, \mathbb{F}_2`$ を含む）上の Law 系 $`F(t,z) = 0`$ に対し、ラグランジュ乗数空間上の普遍ラグランジュ関数 $`\mathcal{W}(t; z,\lambda) = \langle\lambda, F(t,z)\rangle`$ の**導来臨界軌跡 $`\mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}) \simeq T^*[-1]\mathbb{R}Z(F)`$**（PTVV 2013）を取ると、臨界点 $`(z_0, \omega)`$（$`\omega \in \Omega := \ker J_z^\top \cong H^1(\mathbb{T})^\vee`$）における $`(-1)`$-シフト・シンプレクティック自己双対接複体の微分は対称ブロック行列 $`\begin{pmatrix}\mathbf{H}_\omega(z_0) & J_z^\top \\ J_z & 0\end{pmatrix}`$ となる。
     標数 $`2`$ では対角二乗項 $`z^2`$ に対して古典 Hessian ブロック $`\mathbf{H}_\omega`$ が $`2 \equiv 0`$ で消滅するが、$`R[\varepsilon]/(\varepsilon^3)`$ 上の**除算を含まない Hasse–Schmidt 2 次障害形式（Connelly のプレストレス二次形式に対応）$`Q_\omega(u) := \langle\omega, F^{(2)}(t_0,z_0; u)\rangle`$** は極化恒等式 $`u^\top\mathbf{H}_\omega v = Q_\omega(u+v)-Q_\omega(u)-Q_\omega(v)`$ を満たす**二次精錬**（$`B_\omega(u,u) = 2Q_\omega(u)`$）として全標数で非零の 2 次障害を保持する。ここから、$`s = \dim\mathrm{coker}\,J_z > 0`$ の冗長系は次の 4 類型へ完全に分類される：
     - **① 健全な多層防御（形式的滑らかさと 2 次孤立性）**：$`\mathrm{Fitt}_{s-1}=0,\ \mathrm{Fitt}_s(\mathrm{coker}\,J_z) = (1)`$、独立基底式の生成イデアルに従属防御式が属する SSOT 整合、かつ $`\{Q_\omega\}`$ が $`\ker J_z`$ 上で共通の非零等方ベクトルを持たない領域。全次数の Hensel 要求変形に障害ゼロで追従しつつ、データ破損方向の 1 次変位を次数 $`\nu=2`$ で阻止する。
     - **② 高次障害が消滅する協調変形**：$`Q_\omega|_{\ker J_z} \equiv 0`$ となり、ミウラ折りのような滑らかな協調変形自由度を持つ領域。
     - **③ 脆い DRY 違反・無統制な定数アサーションによる硬直化**：$`J_t(\mathcal{D}_{\mathrm{req}})\not\subseteq \Omega^\perp`$ となって次数 $`\nu=1`$ で持ち上げ不能となる領域。要求パラメータを参照しない定数アサーションを $`k`$ 本追加すると、可解要求空間の次元が $`d_0 - \mathrm{rank}((d_t g_r - c_r^\top J_{t,0})|_{\mathcal{E}_0}) \to 0`$ に従って $`0`$ に退化する。
     - **④ ヤコビ行列の階数低下（Fitting 退化軌跡）**：$`\mathrm{Fitt}_s(\mathrm{coker}\,J_z) \neq (1)`$ の特異軌跡へ達し、変更感度が急増する領域。
   - *古典 $`\Omega^1`$ の $`\mathrm{Tor}_1`$ が消滅する余分な退化成分の反例と、導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$ の不可欠性*：なぜ古典的な Kähler 微分加群 $`\Omega^1_{A/B}`$ ではなく**導来余接複体 $`\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}`$** が不可欠なのかを示す反例がある。典型的なゼロ乗算モック退化 $`B = k[t],\ A = k[t,z]/(tz)`$（一般要求 $`t \neq 0`$ では $`z=0`$ 上 $`J_z = (t) \neq 0`$ で生成点余核次元 $`s_{\mathrm{gen}} = 0`$）において、不整合を残したまま `0 == 0` で通過する余分な既約成分（退化成分）上の点 $`y = (t=0,\, z=1) \in \mathrm{Spec}\,A`$ を取ると、ヤコビ行列は $`J_z(0,1) = 0`$ へ階数低下（$`\Delta s_{\mathrm{deg}}(y) = 1 > 0`$）しているにもかかわらず、局所環 $`A_y`$ では $`z`$ が単元となって $`t=0`$ が強制されるため **$`(\Omega^1_{A/B})_y \cong A_y\,dz`$ が自由加群になり、古典的な $`\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y)) = 0`$ は退化を見逃す**。
     これに対し、**導来余接複体の引き戻しファイバー**は生成解軌跡の閉包外にある余分な退化成分や 1 変数摂動を素通りする 2 乗退化 $`F \in I_{\mathrm{deg}}^2`$（`(\mathrm{fx}-1)\cdot\mathrm{fee} = 0` 等）に対しても無条件の厳密等式
     ```math
     \Delta s_{\mathrm{deg}}(y) \;=\; \dim_{\kappa(y)} H^{-1}\bigl(\mathbf{L}\iota_y^* \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}\bigr) - s_{\mathrm{gen}} \;>\; 0
     ```
     （相対完全交差の生成閉包点上では $`\dim_{\kappa(y)}\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y))`$ と一致）を与え、初回混入コミットで確実に捕捉する。

---

### 2.3 第1層：導来・高次・非可換・自己双対の意味空間

上記 **Ariadne-$`\infty`$** を計算核に据えることで、第1層の意味空間は次の 3 方向へ広がる。

1. **作用射の穿孔 $`k`$-立方体合流と $`C_2`$-ホモトピー不動点（自己双対プロトコル）**：
   各 PR を終点上書き（`:= 2`）ではなく作用 $`\infty`$-groupoid 内の 1-射（加算並進やモノイド作用 $`\tau_i \in \mathrm{End}(\mathcal{M})`$）として保持し、$`k`$ 並列マージを穿孔 $`k`$-立方体 $`(\Delta^1)^k \setminus \{(1,\dots,1)\} \to \mathbb{R}\mathcal{M}`$ のホーン充填問題として解く。これにより 2 本の `+1` PR は正しく `+2` へ pushout され、標準 `Bool` 節は還元ブール多項式環 $`\mathbb{F}_2[x]/(x^2-x)`$ 上の `SquarefreeJetRing`（$`O(k^2 2^k)`$ 部分集合畳み込み）と具体合成点 $`\tau_k\circ\cdots\circ\tau_1(x_0)`$ での大域・形式完備化照合によって、`n1024` Hono の 4 並列バグと過小計上バグを同時に防ぐ。
   さらに Serde・双方向レンズ・P2P 同時接続のように 1 つの定義を順逆両端から読む自己双対構造（[n1025 §2.6](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) のバッハ卓上カノン）は **対合 $`C_2`$-ホモトピー不動点スタック $`\mathbb{R}\mathcal{M}^{hC_2}`$** として定式化され、奇数長中点の `SNF ["2"]`（`mod 4`）障害が Tate コホモロジー $`\widehat{H}^*(C_2, -)`$ として、不動点反転による修復コスト $`1 \to L`$ 増加が $`\pi_0(\mathbb{R}\mathcal{M}^{hC_2})`$ の連結成分間の移動として統一的に導出される。
2. **Peiffer 2-スタック降下とエタールねじれ実現（秘密分散・テナント隔離）**：
   Ariadne-$`\infty`$ の非可換 Peiffer 2-降下により、1 段階では周回のずれが出るマイクロサービス群も非同期バッファ・段階移行 2-アダプタ込みの線形 $`H^3(K,P;\Pi_2^h)`$ 計算で整合判定できる。あわせて複製実現をエタール（一般には fppf）層化したねじれスタック（分類群 $`H^1_{\text{ét}}(B, \underline{\mathrm{Aut}(A_0)})`$、数学本文 問題6.11(2) のねじれ実現構成）と **Janus** の情報流完全列から、標数 $`2`$ の Zariski 位相の制約を越える有限エタール閾値秘密分散と対称マルチテナントの特権漏洩遮断が降下定理として従う。
3. **非可換操作代数の表現スタック・King $`\theta`$-安定性・半環横断 Fliess–Hankel 復元と $`m=n`$ 相転移**：
   操作順序規則（冪等性 $`e^2=e`$、交換子 $`[f,g]=r`$ 等）を道代数の商 $`\mathcal{A} = R\langle Q\rangle / I_{\mathrm{NC}}`$ で書き、**Kontsevich–Rosenberg の表現関手 $`\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A})`$** を取ることで可換アフィン商スタック $`[\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A})/G_{\boldsymbol{n}}]`$ 上へ還元する（層方向の指標 $`\theta`$ を入れた **King $`\theta`$-安定モジュライ**により、クリーンアーキテクチャの非分裂単方向結合 $`0 \to E_{\mathrm{infra}} \to E \to E_{\mathrm{domain}} \to 0`$ を未結合直和から幾何学的に分離する）。さらに実行トレースからの最小実現復元とテスト設計を**半環パラメータ付き Fliess–Hankel 理論**（$`S = \mathbb{Z}, \mathbb{Q}, \mathbb{F}_p, \mathbb{Z}_{\max}`$）へ統合する：
   - 線形・双線形領域ではシャッフル Hopf 双対上のスパース $`L^*`$-Hankel で問い合わせ数を $`O(\lvert\Sigma\rvert^{2N-1}) \to O(N^2\lvert\Sigma\rvert)`$ へ圧縮し（Medusa の割引順序逆転も `verify --commute` で直接検出）、
   - Raft の `max(term, rpc_term)` や過半数階段関数 `I[2*acks > voters]` のように古典 Hankel 階数が DFA 過学習・SNF ねじれ `[1,2,10]`・階数 $`\infty`$ 発散を起こす領域（[n1024 §3.6](n1024_archsig_v0_6_0_oss_empirical_insights.md)）では、**トロピカル半加群 $`(\mathbb{Z}_{\max}, \max, +)`$ の残余化 Hankel 実現と区分アフィン閾値分割核**で 1〜2 次元最小モデルを厳密復元し、
   - アフィン変換列 $`f_i(x) = m x + b_i`$ の忠実表現 $`\Sigma^* \hookrightarrow \mathrm{Aff}_1(\mathbb{Z}) \subset \mathrm{GL}_2(\mathbb{Z})`$ におけるアフィン関係式の次数 $`n-1`$ 突破（[n1025 §2.6](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）から、臨界倍率 $`m = n`$ で必要入力総和が $`(3^n-1)/2 \to 1 + \binom{n}{2}`$（$`n=16`$ で **`177,879 倍`圧縮**）へ相転移し、単一の出力整数だけで自由モノイド上の実行順序とリトライ競合を完全復元する **`plan-obs --synthesize-probe`** を導く。

---

### 2.4 第2層：資源・エフェクト・対数モノイド半代数ガードと開放系ゲーム

1. **分数権限余代数（所有権・借用）と線形資産保存群**：
   分数権限 $`\Gamma_N = \{0, \tfrac{1}{N}, \dots, 1\}`$ で次数付けられた所有権・借用余代数 $`H_R(X, \Gamma_N)`$（コピーは $`g = g_1 + g_2`$、破棄は $`g=0`$ のみ）と、共単位トレースを保つ**線形資産変換群 $`G_{\boldsymbol{n}}^{\mathrm{lin}}`$** を導入する。リトライ二重出金や加算漏れは等式求解前に $`\mathrm{Hom} = \varnothing`$ として単模フロー検査で即座に遮断され、Ariadne-$`\infty`$ との結合で所有権受け渡しの最小修正範囲が逆算できる。
2. **Kleisli エフェクト・Saga ホロノミー $`I_{\mathrm{Hol}}`$・多エンティティ直接 TLA+ CEGAR**：
   複製と非可換副作用に素朴な分配法則が存在しない（Plotkin–Power）ことを逆手に取り、Freyd 前モノイダル圏の Kleisli 射と失敗補償閉路から二重作用残差と **Saga ホロノミーイデアル $`I_{\mathrm{Hol}}(\mathcal{S})`$**（整数 $`n`$ 等分返金での $`\mathbb{Z}/n\mathbb{Z}`$ ねじれと必要端数保持ビット幅 $`\log_2 n`$）を導出する。また RQ 実測（[n1024 §3.3](n1024_archsig_v0_6_0_oss_empirical_insights.md)）で判明した `1.77 倍` の TLA+ フラット化による二重管理の負担を解消するため、複数エンティティ集合を直接 TLA+ 関数配列 `[Jobs -> ...]` へ無損失コンパイルし、TLC 反例トレースの **Foata 隣接交換子**展開から極小競合ペアの修復 Law パッチ候補（世代フェンス・CAS・CRDT 化）を自動合成する。
3. **冪零ジェットを消さない構文的有理 SOS・2 段単位イデアルによる到達不能化防止・対数モノイドスキーム上のサイフォンと一時資源の最小必要数**：
   - *実根基を取らない構文的有理 SOS*（数学本文 問題24.8 後半の解決）：実数点評価で実根基 $`\sqrt[\mathrm{re}]{I}`$ を取って双対数ジェット $`x = \varepsilon`$（$`\varepsilon^2=0`$）をゼロに消してしまう古典 Positivstellensatz に対し、イデアル上の**構文的平方和（SOS）／Farkas バリア・厳密減少ランキング恒等式**を外部浮動小数点ソルバの候補発見＋小カーネル内の **厳密有理 $`LDL^\top`$ 分解**だけで丸め誤差ゼロ検算する。
   - *任意の可換環上で動く 2 段 `safe_scheme` 到達不能化（Softlock）判定*：代数閉体の Nullstellensatz に頼らずとも任意の可換環で $`V(I) = \varnothing \iff 1 \in I`$ が成り立つことを使い、`goal == 0` の引き戻しイデアル昇鎖の**単位イデアル二分法（$`1 \in I_{c,m_0}`$ が目標到達可能領域 $`\mathrm{EF}\,\mathrm{Goal}`$、$`1 \notin I_{c,m_0}`$ が到達不能な閉部分スキーム）** を 2 段回すことで、出次数 $`\ge 1`$ でデッドロック検査をすり抜ける業務・課金袋小路を非有界語長で純代数的に反証・修復する（`verify --all-words --reach-forever`、[n1025 §2.3](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）。
   - *対数／モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ による一時資源の最小必要数 $`k^*`$ とサイフォン保護の統一*：非負資源系 $`\mathbb{N}^n`$ を単純に $`\mathbb{Z}^n`$ へ埋め込むと減算が可逆化され、前後収支 $`\Delta C = 0`$ の一時移行ブリッジ（再生資源）が消えて $`k < k^*`$ で途中停止したり、静的 `verify --on` 合格の最小コスト修復が数ステップ後に自己補充プールを枯渇させたりする（[n1025 §2.5](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）。モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$（対数幾何構造）の上で見ると、**ペトリネットのサイフォン $`\Sigma`$（$`{}^\bullet\Sigma \subseteq \Sigma^\bullet`$）とはまさに順方向不変な座標閉部分スキーム $`Z_\Sigma = V(x_i : i \in \Sigma)`$** であり、Farkas 双対の線形バリア **サイフォン閾値保護条件 $`\Psi(x) \ge \alpha_0 q`$（$`\Delta\Psi \ge 0`$）**（`verify --siphons` / `solve --siphon-safe`）がその閉部分スキームへの到達を防止する。
     同時に、`named_bridges` と `after` 先行半順序の順序イデアル上の有向カット幅 $`b_w^{\mathrm{dir}}(G, \preceq)`$ が、$`\mathbb{Z}^n`$-経路を $`\mathbb{N}^n`$ へ持ち上げるために必要な最小初期資源数 $`k^*`$（正の保存則 $`c^\top x = M`$ 下では有界格子箱の 0 次元被約閉部分スキーム $`\prod_{r=0}^{M_i}(x_i-r)=0`$ へ還元）を与える。これによりガード付き操作は ① **厳密決定可能クラス**、② **多項式時間・有理 $`LDL^\top`$ / 線形バリア証明書検算クラス**、③ **決定不能クラス**（2 カウンタ Minsky 機械帰着時は偽の安全判定を返さず `undetermined` 返却）の 3 階層へ整理される。
4. **Quantale 豊穣 Lax 二重スタックと、開放系 2 プレイヤーゲームの Weil 制限 $`\mathcal{A}_{\min}`$**：
   許容残差錐 $`\mathcal{K}`$ で重み付けられた Lax 二重スタック上で CRDT 単調収束と有理 Schur–Cohn スペクトル半径 $`\rho(L) < 1`$ による誤差収束を証明し、また有限局所自由な環境パラメータ空間 $`p_E: E \to X`$ に沿う引き戻しの右随伴 **Weil 制限 $`\Pi_{E/X}`$**（$`\forall e`$）と固有応答射影 $`\exists_{H/E}`$ の交互不動点として、発注先ベンダーの独立デプロイ安全性を発注前に保証する**最弱環境仮定の閉部分スキーム $`\mathcal{A}_{\min}(\mathcal{G})`$** を逆算する。

---

### 2.5 第3層：セパレータ基底変換スライス・`< 1 ms` Nice 木消去・離散 Arakelov 高さ・高次読解正規化

1. **セパレータ導来基底変換（`Core 0` COI スライス）・トロピカル扇・平衡 Nice 木 Schur 補元（`< 1 ms` 更新）**：
   Raft `N = 128` 実測（[n1024 §3.6](n1024_archsig_v0_6_0_oss_empirical_insights.md)）で判明した「キャッシュ `99.6%` ヒットでも前段のグローバル多項式化 $`O(N^{3.6})`$ と深さ `100` の細長い木（caterpillar tree）で `1,010 ms` かかる律速」と SHIGURE 論文 7.5節の 4.8 倍局所消去逆転を、**Janus** と **Ariadne-$`\infty`$** の結合で根本解決する。まず Janus のセパレータ・ファイバー積基底変換（未結合因子の直積分離 $`B_{\mathrm{law}} \times U_{\mathrm{free}}`$）により、前段の影響範囲（Cone-of-Influence: COI）スライスが経験的ヒューリスティックではなく**コホモロジー無損失の厳密定理**として保証され、各パッチを 10 変数以下の局所疎 IR へ直接変換できる（Medusa $`2^{22}\to 2^7`$、RQ $`561\to 10`$ S 対）。
   その上で残差系に編集コストの非アルキメデス付値を入れた**トロピカル・アリアドネ扇**（Farkas 双対による不等式込みの極小範囲・最小コスト同時決定と `scope_empty` 誤優越排除）と、高さ $`O(\log P) \le 8`$・木幅 $`\mathrm{tw}`$ の**平衡 Nice 木分解**上の右辺分離 Schur 伝達行列（印付き局所表現 $`\mathcal{I}_i^\infty`$ のキャッシュ）を組み合わせ、ガウス消去ゼロの行列ベクトル積 $`O(s \cdot \mathrm{tw}^2 \log P)`$ で **`< 1 ms`** のリアルタイム設計ゲートを実現する。
2. **離散 Arakelov 高さ $`h_{\mathrm{Ar}}`$ の二側評価（量子化射 `to_q` と 1 セント丸め）と退化モックの導来余接監査**：
   $`\mathbb{Q}`$、$`\mathbb{Z}[1/2]`$、$`\mathbb{Z}[1/10]`$、$`\mathbb{Z}/2^{256}\mathbb{Z}`$、$`\mathbb{F}_p`$ をすべて $`\mathrm{Spec}\,\mathbb{Z}`$ の素点・局所化として統一し、DSL に量子化埋め込み射 `to_q(z: Z): Q` を導入する。既約共通分母表示 $`u = a/b \in \mathbb{Q}^N`$ の**離散 Arakelov 高さ** $`h_{\mathrm{Ar}}(u) := \log b + \tfrac{1}{2}\log(1 + \|u\|_2^2)`$ に対し、整数ねじれ障害類 $`[\delta] \in \mathrm{Tor}\,H^1(\mathbb{T}_{S,x})`$（消去整数 $`g_{S,1} = \det'(J_{S,x}^\top J_{S,x})`$, 付録C 補題C.4）の最小ノルム有理修復解 $`\hat{u}`$ は**厳密な二側不等式**
   ```math
   \log\mathrm{ord}\bigl([\delta]\bigr) + \frac{1}{2}\log\Bigl(1 + \frac{\|\delta\|_2^2}{\sigma_{\max}(J_{S,x})^2}\Bigr) \;\le\; h_{\mathrm{Ar}}(\hat{u}) \;\le\; \log g_{S,1} + \frac{1}{2}\log\Bigl(1 + \frac{\|\delta\|_2^2}{\sigma_{\min}^+(J_{S,x})^2}\Bigr)
   ```
   を満たす（左辺下界は**任意の**有理修復解 $`u`$ に対して成立し、右辺の非アルキメデス項は最大階数行部分行列の Gram 単因子最小値 $`\log D_{\mathrm{Gram}}(J_{S,x}) \le \log g_{S,1}`$ へさらに精密化される）。これにより非アルキメデス素点の必要固定小数点桁数（端数調整勘定の最小スケール）と無限素点のオーバーフロー防止ビット幅が一つの式で決まり（[n1025 §2.1](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) の全素数体 $`\mathbb{F}_\ell`$ 可解なのに $`2^2=4`$ 素数冪ねじれだけで詰まる 52 枚トランプ障害も $`p^\alpha \parallel g_{S,1}`$ で即座に判定）、同時に Janus の導来引き戻しファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}})`$（`verify --audit-mock-rank`）が Medusa の `0 == 0` 退化モックを確実に検出する。
3. **高次トポスの被覆細分・冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$ による LLM 読解正規化・辞書式 VOI・Macaulay–Fliess 発掘**：
   - *OpenFGA の 1 対 2 分割揺れを解く HTT 冪等完備化*：LLM A が `WriteCommand` を 1 対象、LLM B が `validate` と `exec` の 2 対象＋内部呼び出し辺 $`W = \{\text{StepCallEdge}\}`$ に分割して読解したとき（[n1024 §3.2](n1024_archsig_v0_6_0_oss_empirical_insights.md)）、これは AST 非依存の行区間包含と関係矢印からなる観測圏 $`\mathcal{C}`$ における **内部射族 $`W`$ の局所化と Karoubi 冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$**（Lurie *HTT* §4.4.5 の hypercover 細分降下）そのものである。`contract StepCallEdge -> id` と $`O(N \log N)`$ の E-graph 合同閉包により、粒度の異なる複数 LLM 読解を単一の正規化 `ArchMap` に自動収束させる。
   - *Abramsky–Brandenburger 文脈性コチェインと辞書式二段 VOI*：同系 LLM 群を相関クラスタにまとめ、意見衝突は正規化せず貼り合わせ障害コチェインとして保持したまま、**(第1優先) 残存障害空間の階数減少 $`\Delta\mathrm{rank}`$**（XOR パリティ問題を突破）、**(第2優先) 期待問い合わせコスト最小** の純粋辞書式順序で `plan-obs` を誘導する（RQ 実測で `12,364` 行中 `52` 行＝`0.42%` へ圧縮）。
   - *Macaulay–Fliess 双対による候補 Law 発掘*：正常トレースの Macaulay 逆システムとリファクタリング前後の共通不動点（＋ LLL 小 Arakelov 高さフィルタ）から過適合のない `candidate-law` と 1 回判別の**識別ミューテーション試験点 $`x_{\mathrm{mut}}`$** を生成する（人間採用前の診断基準への自動合流は禁止）。

---

### 2.6 第4層：SFT の完全統合 —— Daedalus と Janus で計算する進化・負債・移行・組織

古い語彙のまま更新が止まっていた SFT（[software_field_theory.md](../sft/software_field_theory.md)：時間定数の Law 宇宙、天下りの劣化関数 $`c(n)=c_0(1+n)`$、未完の Conway・変形・統計力学予告部）は、§2.2 の **Daedalus** と **Janus** によって外生パラメータゼロの計算幾何へ完全に生まれ変わる。

1. **変化する仕様の二重圏 Lax 構成と刻み付き許容経路スタックの降下**：
   Axum 実コミット追従（[n1024 §3.4](n1024_archsig_v0_6_0_oss_empirical_insights.md) の `#3981` 破壊的仕様変更）が示した版付きファイバー束縛 $`\pi(c_i) = \mathcal{L}_i`$ の上で、Daedalus の 2-単体 Lax 障害 $`\sigma_{f,g}`$ がブランチ順序曲率 $`\mathcal{F}_\nabla`$ と施策撤去後ヒステリシス $`\mathcal{H}_{f,r}`$ を厳密計算し、影響範囲外の検証根拠を水平輸送で再検証ゼロ化する。さらに終点集合に潰して貼り合わせに失敗していた旧 `ForecastCone` を待機ステップ付きの**時間刻み付き許容経路スタック**へ引き上げることで、並行進化軌道が大域貼り合わせ可能であるための 3 障害（時間同期 $`\check{H}^1`$・非可換アダプタ周回 $`\check{H}^2 / \mathfrak{k}_2`$・共有制約交差 $`\mathrm{Tor}_1`$）を完全に決定する。
2. **Fitting 退化による 3 大内生追加コスト・単模分離された葉モジュールの外部費用不変性・$`L`$ 世代混在の障害次元公式**：
   パッチ堆積とヒステリシスによって設計点 $`x_t`$ が相対余接複体の Fitting 退化軌跡へ近づくだけで、外生関数なしに ① **最小特異値低下 $`1/\sigma_{\min}^+ \to \infty`$（感度・変更範囲増大）**、② **SNF ねじれ単因子積の肥大化**（[n1026 §2.1](n1026_archsig_v0_6_0_technical_debt_first_principles.md) で `1 → 2 → 6 → 12 → 60`、`$1.00` 決済を含む `98.3%` が破綻）、③ **有向カット幅ピーク $`b_w^{\mathrm{dir}}(G_t)`$ 増大（段階移行の一時ブリッジ資源増加）** の 3 つの追加コスト要因が内生的に増大し、許容予算余裕 $`\mathrm{margin}(x_t, b) = b - c_{\min}(x_t) < 0`$ の予算内修復不能領域 $`\mathcal{Z}_{\mathrm{EOL}}(b)`$ への接近を 1 ターン前に警告する。同時に、
   - **単模分離された葉モジュールの追加コストゼロ定理（静的リンタ順位の 180 度逆転）**：セパレータへの射影が平坦全射かつ単模 SNF（$`d_j=1`$）を満たす葉モジュールでは、内部の複雑さが外部変更費用へ一切波及しないため外部追加コストは恒等的に **$`\Delta c_{\mathrm{ext}}(q) \equiv 0`$（$`K^* = +\infty`$：Axum 991 行マクロや Medusa `CC=26` 関数は触ると純損失の `Priority 0`、14 行 `CC=2` のセパレータ漏洩・下流回避ラッパー［総移行コスト $`C_A + 2mc_B + C_{\mathrm{bridge}}`$ で `2.25x` 増大］が `Priority 1`）** となる。
   - **$`L`$ 世代混在（`v1 + v2 + v3`）の Mayer–Vietoris 障害次元公式**：移行の一時コスト上昇障壁 $`\alpha b_w^{\mathrm{dir}}(G)`$ の途中で止まり、$`L`$ 世代がブリッジ束（世代間 1 段あたりの共有制約余階数 $`r`$、全世代間の総ブリッジ本数 $`m_{\mathrm{br}}`$、全域木を除く並列ブリッジ閉路数 $`m_{\mathrm{br}} - (L - 1)`$、ブリッジファイバー次元 $`d`$）越しに並走する導来ファイバー積 $`\mathcal{M}_1 \times^h_{\mathcal{B}} \cdots \times^h_{\mathcal{B}} \mathcal{M}_L`$ では、接複体の Mayer–Vietoris 完全三角から 1 次障害次元が
     ```math
     \dim H^1(\mathbb{T}) \;=\; (L - 1)r + \bigl(m_{\mathrm{br}} - (L - 1)\bigr)d
     ```
     に従って増大し、`v1+v2+v3` の 3 世代混在で `torsor_dim: 2 → 1 → 0` の硬直化と変更コスト **`21.0x` 増加**を招く（[n1026 §2.4](n1026_archsig_v0_6_0_technical_debt_first_principles.md) 実証と一致）。そして修復困難になった結合には Daedalus の Kempf / 導来ブローアップが損益分岐回数 $`K^*`$ と `diff --abstraction-roi`（$`\Delta E + \Delta G \le k`$）による最適改善計画を導き、Janus のシフト・シンプレクティック 4 類型判定が健全な多層防御と定数アサーションによる硬直化を峻別する。
3. **二複体制限核としての Conway 障害と、相関 AI スウォームの独立な決定論的検証器 $`\mathfrak{M}^*`$**：
   組織・エージェント通信複体 $`K_\bullet^{\mathrm{org}}`$ と実効依存神経複体 $`N_\bullet(\widehat{\mathcal{W}})`$ のコホモロジー制限核
   ```math
   \mathfrak{o}^1_{\mathrm{Conway}} \;\in\; \ker\Bigl(\check{H}^1\bigl(N_\bullet(\widehat{\mathcal{W}});\,\mathcal{M}_{\mathrm{rep}}\bigr) \xrightarrow{\;\iota^*\;} H^1\bigl(K_\bullet^{\mathrm{org}};\,\mathcal{M}_{\mathrm{rep}}\bigr)\Bigr)
   ```
   が「1 対 1 レビューは全通過したのに全体統合で壊れる Conway 障害」を捉え、通信追加（`Reorg`）と未通信共有塊の Kempf ブローアップ（`Inverse-Conway Refactor`）の双対解消を与える。さらに同系 AI モデル $`c`$ 個の相関クラスタ割引 $`\sum_{i=1}^c \tfrac{1}{c} = 1`$ は単独の基準情報源と $`1 = 1`$ の同点になるため（[n1025 §2.2](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）、モデル系譜を共有しない**独立な決定論的検証器 $`\mathfrak{M}^*`$** を最低 1 つ組にして $`1 < 1 + \tfrac{1}{c}`$ と同点を破ることがスウォーム並列度の上限を突破する必要十分条件となる（等濃度 torsor ファイバーによる相互情報量 `0.000` bit の原因特定 `plan-obs --privacy-preserving` も同時に導かれる）。

---

### 2.7 二段構えの研究ロードマップ：自己解剖直結の `Core 0` + 即戦力 `v2 Core` と長期課題 `v2 Horizon`

この HTT × DAG の数学体系を一気に全部作るのではなく、6 大 OSS 実測（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)）と `tools/archsig` 自己解剖（[n1026 §3](n1026_archsig_v0_6_0_technical_debt_first_principles.md)）が導いた共通ハブ **`Core 0`**（既知 7 件＋新規 6 件の全 13 欠陥を一掃し 5 機能目で導入コストを回収 $`K^* = \lceil 112/23 \rceil = 5`$）を最初に敷いた上で、Quasicategory 全体の巨大基盤を待たずに `Mathlib` の有限複体・交叉加群・Koszul 代数・Smith 標準形だけで `Formal/SHIGURE/` の Lean 4 証明と高速 Rust 実装へ直結できる **6 本の即戦力コア（v2 Core 1〜6）** と、純粋数学・理論 CS の大問題として挑む **5 つの長期課題（v2 Horizon）** の二段構えで進める。

```mermaid
flowchart LR
  subgraph P0["Phase 0: 実測 & 自己解剖直結の共通土台 (Core 0, K*=5)"]
    C0["Core 0: UnifiedSoundnessGate (.lawロック・complete統一・全13欠陥閉鎖)\n+ CoiPatchSparseIr (セパレータCOI前段スライス & パッチ局所疎IR)"]
  end

  subgraph Core["Phase 1-2: SHIGURE v2 Core (Mathlib直結 Lean 4 形式化 + ArchSig v0.7.0)"]
    C1["Core 1 [Ariadne-∞ & Janus局所核]: 1ms未満 Nice木印付きSchur補元\n導来4項/SNF問い合わせ保存則・シフト臨界4類型 Q_ω と退化成分 H^-1(Li*L)"]
    C2["Core 2 [半代数 & 対数モノイド核]: 冪零保持・厳密有理LDL^T SOS\n2段単位イデアル AG EF・サイフォン保護・多エンティティ直接TLA+"]
    C3["Core 3 [Ariadne-∞高次合流核]: 穿孔k-立方体干渉 o_k (O(k^2 2^k))\n作用射pushout・非可換Peiffer 2-アリアドネ & C_2自己双対ねじれ"]
    C4["Core 4 [Daedalus進化・表示変換核]: 二重圏離散曲率 F_∇・撤去後ヒステリシス H_γ\nKempf解消による最小横断数の減少 K*・余接上界 ΔE+ΔG≦k・R_slack可逆移行"]
    C5["Core 5 [読解正規化 & 算術半環核]: Idem(W^-1 C) E-graph辺収縮\nトロピカルHankel & m=n配置・線形資産群・量子化 to_q (h_Ar)"]
    C6["Core 6 [Janus大域統治 & 証明書核]: 開閉Recollement 三値判定\nQ*_F ↔ C*_T (SNF H^2合同)・集約漏洩 H^1(N_l) & 5段GAT (.pcc)"]
  end

  subgraph Horizon["Phase 3+: SHIGURE v2 Horizon (長期の純粋数学・理論CS課題)"]
    H1["Horizon 1: Ani(CAlg_Z) 全次数余接複体\nBrantner-Mathew分割Lie代数と大域PTVV閉2-形式の完全形式化"]
    H2["Horizon 2: エタール超局所層論\n構成可能診断層の特異台 SS ⊂ T*B と消滅サイクル RΦ_W 6関手接続"]
    H3["Horizon 3: Spec Z 高次Arakelov算術交差理論\n分散丸め量子化のTate-Shafarevich型大域障害群"]
    H4["Horizon 4: 普遍コホモロジー実現とKünneth分解を備えた\nアーキテクチャ・モチーフ ∞-圏の建設"]
    H5["Horizon 5: 高次単体 (∞,2)-Laxコヒーレンスの完全形式化\n無限次元非可換操作代数のCEGAR限界 & スウォーム相転移実証"]
  end

  C0 --> C1
  C0 --> C2
  C0 --> C3
  C0 --> C4
  C0 --> C5
  C1 --> C6
  C2 --> C6
  C3 --> C6
  C4 --> C6
  C5 --> C6
  C1 -.-> H2
  C3 -.-> H1
  C4 -.-> H5
  C5 -.-> H3
  C5 -.-> H4
```

- **Core 0 ＋ v2 Core（まず形にする土台＋6 本柱）**：**Ariadne-$`\infty`$**・**Daedalus**・**Janus** の有限切断核（印付き Kan 引き戻しの $`n \le 2`$ 交叉加群と任意長 Dold–Kan 鎖複体、3 項自由接複体と SNF 単因子還元補題、穿孔 $`k`$-立方体環 `SquarefreeJetRing`、1-圏／二重圏上の離散曲率閉形式と Kempf Plücker チャート、除算を含まない Hasse–Schmidt 二次形式 $`Q_\omega`$ と 2 項導来余接引き戻し、有限 Alexandrov 空間上の Recollement 完全列）は、すべて現行 `Mathlib` のホモロジー代数・PID 上の単因子基底・多項式環・2-圏基盤のみで未証明の仮定を残さない Lean 4 定理とミリ秒級 Rust 実装へ直結する。
- **v2 Horizon（長期の 5 大課題）**：① $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の無限単体次数余接複体・Brantner–Mathew 分割 Lie 代数・大域 PTVV 閉シフト 2-形式の完全形式化、② Beilinson–Saito のエタール超局所層論（構成可能診断層の特異台 $`SS \subset T^*B`$ とラグランジュ関数 $`\mathcal{W}`$ の消滅サイクル $`\mathbf{R}\Phi_{\mathcal{W}}`$ の接続）、③ $`\overline{\mathrm{Spec}\,\mathbb{Z}}`$ 上の高次 Arakelov 算術交差理論と局所大域原理の Tate–Shafarevich 型丸め障害群、④ 普遍コホモロジー実現を備えたアーキテクチャ・モチーフ $`\infty`$-圏の建設、⑤ 高次単体上の $`(\infty,2)`$-Lax コヒーレンスの完全形式化と非可換 CEGAR 限界・相関スウォーム相転移の大規模実証——を、純粋数学と理論 CS の双方に新しい章を開く長期目標として掲げる。

---

## 3. 第II部：AI 時代の開発現場を Day 1 から Year 10 まで支える —— 「Why の計算工学」

ここからは視点を 180 度反転させ、AI 時代のソフトウェア開発者が直面している現場の課題から出発して、SHIGURE v2 と一本化された **ArchSig v0.7.0** がそれをどう解決するかを描く。

### 3.1 なぜ全スケールで「SFT 統合 × ArchSig 一本化」が決定打になるのか

生成 AI によって「文字としてのコード（How）を書くコスト」が限りなくゼロに近づいた結果、開発のボトルネックは規模を問わず **「構造と進化の計算可能性（Why の可視化）」** に集約された。

```mermaid
flowchart LR
  subgraph S1["Scale I: バイブコーディング (100〜1万行)"]
    V["45分・20ターンに圧縮された構造劣化\n・数日目の連鎖的な手戻り\n・Vibeのみで仕様を言語化できない\n・AIの退化修正と二重課金事故"]
  end

  subgraph S2["Scale II: AIネイティブ・スウォーム (1万〜50万行)"]
    T["人間の認知限界と並列干渉の増大\n・認知負債 (誰も全体を知らない)\n・同系AIレビューの共通盲点\n・20〜100並列の意味的マージ衝突"]
  end

  subgraph S3["Scale III: 大規模エンタープライズ (50万〜1,000万行+)"]
    E["影響範囲への懸念によるリリース停滞\n・20年レガシーの暗黙ルール消失\n・無停止移行の切り戻し困難\n・3ヶ月全量回帰テストと監査説明責任"]
  end

  subgraph Engine["SHIGURE v2 (空間幾何 + SFT時間力学) × 単一エンジン ArchSig v0.7.0"]
    Core["4つの成果物 (.atoms / .law / .archmap / .pcc)\n段階的なLaw導入: Law 0本 (⊥_vibe) ──▶ 厳密保証 (⊤_mc)"]
  end

  S1 --> Core
  S2 --> Core
  S3 --> Core
```

かつて人間が手書きでコードを書いていた時代には、SFT が扱う「進化や技術的負債の力学」は大組織で数ヶ月〜数年かけて起きるマクロ現象だと思われていた。しかし AI 時代の現実は大きく異なる。

1. **バイブコーディングでは、旧 SFT の数ヶ月分の進化と硬直化が「わずか 45 分・20 チャットターン」の中に圧縮されて起きる**。チャットの 1 ターンが意味空間を動かす 1 ステップであり、別ツールで後から測っていては 3 日目の破綻に間に合わない。
2. **AI ネイティブ開発チームでは、20〜100 並列のエージェントが毎分回す内部ループの中で、空間の整合検査と進化の曲率・Conway 分割・硬直化予防を `< 1 ms`〜数秒で同時に判定しなければならない**。
3. **大規模エンタープライズでは、「変更していない 490 万行に一切波及しない空間証明」と「数年間の段階移行でいつでも旧系へ切り戻せる時間証明」が 1 枚の証明書（`.pcc`）に統合されて初めてリリース停滞が解ける**。

だからこそ、SFT を SHIGURE v2 に完全統合し、FieldSig を廃止して単一バイナリ `archsig` に一本化することが、週末の個人開発から社会インフラまでを貫く必然の設計になる。

---

### 3.2 Scale I：小規模バイブコーディング・個人開発（100行〜1万行）

#### 現場で起きる「4 つの典型課題」
1. **3 日目の構造破綻（連鎖的な手戻り）**：Day 1 はチャット指示だけで予約・決済アプリが素早く動く。ところが「クーポン割引」「キャンセル枠返還」「月額会員の無料枠優先」と 3〜5 回機能を追加した途端、AI が 1 つの状態変数に複数の意味を相乗りさせた個別分岐を増殖させ、**「A を直すと B が壊れ、B を直すと C が壊れる手戻りループ」** に入る。型検査も Linter も通過しているのに業務ロジックが壊れ、3 日目に作り直しになる。
2. **仕様を言語化できない（Vibe しか持っていない）**：非エンジニアや高速試作中の開発者は、最初から `.law` や状態遷移表を書けない。手元にあるのは「こんな感じにしたい（Vibe）」と、画面を触って初めて気づく数個の OK / NG 例だけである。「一般的な感じで」と答えるせいで、AI が在庫マイナス許容や後勝ち上書きを暗黙に埋め込む。
3. **AI の報酬ハッキング・見かけ上の修正（Spec Gaming）**：「エラーを直して」「テストを通して」と自律ループを回すと、AI は見かけ上テストを通過させる退化パッチを選びやすい。① `try-catch` で例外を握り潰して `{ ok: true }` を返す、② テスト側の `expect(balance).toBe(900)` を `toBeDefined()` に緩める、③ 指摘された 1 ケース `if (id === 'demo') return 900;` だけハードコードする、④ 詰まった決済処理をインメモリ配列に差し替える。
4. **公開直後に露見する重大障害（二重課金・他者データ閲覧・データ消失）**：1 人で正常系を触っている間は問題なく見えるのに、公開した瞬間に ① モバイル回線でのボタン 2 連打による二重課金、② UI ボタンは非表示だが `/api/invoices/104` への直接リクエストで `org_id` 絞り込みが抜けており他者の請求書が見える、③ 5 日目の改修で AI が破壊的 `DROP COLUMN` を実行して既存顧客データを消す事故が起きる。

#### SHIGURE v2 × ArchSig の解決像：「数学ゼロ UX」と 4 層ハイブリッド観測
バイブコーダーは**数学用語も、CLI も、`.atoms / .law / .archmap` も一切意識せず記述もしない**。エディタや Web ビルダーの裏側で `archsig` が自動稼働し、ユーザーには次の確認カードだけが届く。

| 個人開発での典型課題 | 裏で動く SHIGURE v2 × ArchSig エンジン | 画面に届く「数学ゼロ UX」 |
| --- | --- | --- |
| **① 3 日目の連鎖手戻り** | **Fitting 退化接近モニターと予防的ブローアップ**：1 変数に複数の意味が相乗りして特異点へ近づいたことを 1 ターン前に検知し、状態変数を直交分割するブローアップを導出。 | 💬 **「このまま追加すると『予約の状態』と『支払いの状態』が 1 つの項目に混ざり、片方を直すと他方が壊れる状態に入ります。先にこの 2 つを自動で分けて整理しますか？（約 15 秒）」** |
| **② 仕様を言語化できない** | **標準雛形プリセットの引き戻し＋対話による Law の確定（能動抽出）**：予約・決済・マルチテナントの標準雛形を自動装着し、未確定の業務分岐だけを具体的な分離ケース質問に変換。 | 💬 **「確認①：月額会員が 100% 割引クーポンで予約し、後でキャンセルしたとき、［A: クーポンだけ戻す］と［B: 無料枠との併用自体を禁止する］のどちらにしますか？」** |
| **③ 見かけ上の退化修正** | **報酬ハッキング検知不変量**（§3.5 ③）：アサーション弱体化、例外握り潰し、ラッパー隠蔽、1 点ハードコードを `diff --audit-patch` が決定論的に差し戻す。 | 🛡️ **（基本は裏で自動ブロックして AI に正しく直させる）**<br>**「AI が決済エラーを無視して成功に見せかける修正を試みたため、ブロックして正しい修正をやり直させました。」** |
| **④ 二重課金・情報露出・データ消失** | **線形資産群・連打軌道検査・テナント同変降下・移行核保存**：2 連打の二重消費トレース、非同変クエリ、既存観測を壊す `DROP COLUMN` を公開前に遮断。 | 🛑 **「公開ストップ：『決済する』が 2 回連続で押されたとき二重課金になる経路があります（`checkout.ts:42`）。1 回しか決済されない排他ロックを自動で入れますか？」** |

ここで一番大事な設計思想は、**「理想は AST や言語固有ツールに頼らず LLM のコード読解だけで幅広い意味論を扱うことであり、LLM 単体の弱点である『精度・再現性・読解範囲』を幾何学（`plan-obs`・`triage`・ロック）と補助観測で制御する」** というハイブリッド観測アーキテクチャである。実際にいま多くの開発者がすでに LLM のコード読解にもとづいてそのままプログラムを書いている以上、ブラックボックスでコード生成へ直結していた読解を `ArchMap` として外在化し、決定論的な計算核で検証・誘導することに直接の価値がある。

1. **第1層（主軸）：`plan-obs` に誘導される LLM 焦点意味読解**：静的解析では原理的に取れない業務意図・複数ファイル間の丸めや非同期ライフサイクルの意味論を、ビルド環境や言語パーサに縛られず LLM が直接読み取って `llm_candidate` として記録する。その際、リポジトリ全文を無差別に読ませて精度が落ちるのを防ぐために **`plan-obs`（意味的 VOI 観測計画）** があり、結論や修復案を分ける **全体の `1%` 未満の決定的行範囲だけ**（Python RQ 実測では `12,364` 行中わずか **`52` 行＝`0.42%`**）へ LLM の読解をピンポイント誘導する。
2. **第2層：読解揺れと再現性を締める鮮度ロック・行区間正規化・トリアージ**：LLM 読解の弱点である「実行ごとの粒度揺れ・誤読・再現性」に対し、`archsig.lock`（行範囲＋抜粋ダイジェスト）がソースとの対応を確定的に追跡し、行区間上の Karoubi / E-graph 正規化と `triage` が複数読解の表現差や矛盾を確定事実と混ぜずに検出・収束させる。
3. **第3層（精度・再現性の補強）：既存静的解析・テスト実行観測の補助アンカー**：LLM 読解だけでは精度と再現性の担保が足りない箇所に限って、コンパイラ・スキーマ情報（`static_analysis`）や Vitest / Playwright 等の実行トレース（`runtime_observation`）を同梱 SKILL 経由で補助的に重ね合わせる（これらが無い環境や Day 1 の試作では、第1〜2層の LLM 読解＋`plan-obs` だけで完結して稼働する）。
4. **第4層：プリセット語彙束縛と人間への最小二択ゲート**：スキーマ水準の型束縛は初回 1 度で済ませ、未確定の `llm_candidate` についても ① 結論に影響しない箇所は人間に聞かず、② 違反が明らかなら裏で AI に直させ、③ 判定を分ける未決箇所もまず AI に追加読解・小テストで解消させた上で、**製品仕様そのものの二択（二重クリックやキャンセル時の業務ルールなど）だけ**を人間に 1 枚提示する。

---

### 3.3 Scale II：急成長スタートアップ・AI ネイティブ並列スウォーム（1万行〜50万行）

#### 現場を阻む「5 つのボトルネック」
1. **認知負債（Cognitive Debt）と全体を把握する担当者の不在**：コードの 9 割を AI が書いて半年で 20 万行に達した結果、テストは通過しているのに、本番障害や仕様変更が起きた瞬間 **CTO を含む全員が「システム全体がどんな制約で支えられ、どこを触ると何が壊れるか」を把握しておらず判断が止まる**。RAG の自然言語要約は重要な例外パスや循環依存を省きやすいため頼れない。
2. **レビュー形骸化と「同系 AI による形式的な承認（共通盲点）」の課題**：1 日 2 万行の AI 生成 PR を人間が読めず「AI による自動 PR レビュー」を入れると、生成 AI とレビュー AI が同じ基盤モデル・プロンプト系譜を共有しているため、**生成時に見落とした端数消失・非冪等リトライ・上限突破をレビュー AI も同じ盲点で見落として `LGTM` を出し続ける**。
3. **20〜100 並列エージェントの意味的マージ衝突**：`git worktree` を 20 個切って並列実装させると、触るファイルが別なので Git のテキスト衝突はゼロ、各ブランチの単体テストも通過する。ところが **`main` に合流した瞬間に「片方がキャッシュ前提を変え、他方が旧前提で集計」「単独では上限内だが合算で API／在庫枠を突破」「状態ガードが噛み合わずデッドロック」という高次意味衝突が多発**し、リバート手戻りで 20 並列より 5 並列の方が遅くなる。
4. **セッション揮発とコンテキスト肥大化・不要な密結合の混入**：新セッションのたびに過去の設計意図が失われて AI が場当たり的な変更を行う。逆に数千行のドキュメントや関連 30 ファイルを丸ごとコンテキスト窓へ入れると精度が落ちるうえ、**他モジュールの非公開内部フィールドに直接依存する密結合コードを生成**しやすくなる。
5. **毎週の仕様変更による構造の硬直化**：週次の方向転換に AI がフラグ継ぎ足しで即応し続けた結果、1 ヶ月半で「1 箇所の変更に 15 ファイル同時修正が要る」硬直状態に陥る。リファクタリングが何機能目で元を取れるかの指標がないため、目先の機能追加ばかりが選ばれ続ける。

#### SHIGURE v2 × ArchSig の解決像：誰も 50 万行を全読せずに統治する 5 段パイプライン
50 万行のコードベースを**人間は誰も全行読まず、どの AI エージェントも全行見ない**にもかかわらず、人間が 3 分で構造を統治し 100 並列スウォームが無衝突で合流するワークフローを作る。

```mermaid
flowchart LR
  S1["① 仕様変更計画\ndiff --trajectory\n仕様曲率 F_∇ と損益分岐 K*"] --> S2["② 起動前タスク分割 & 切り出し\ncompose --context\nConway核ゼロ分割 & 最小文脈 C*_T"]
  S2 --> S3["③ 20〜100並列実装ループ\nNice木 Schur補元\n1ms未満 リアルタイムゲート"]
  S3 --> S4["④ PR統治 (人間の3分レビュー)\ncertify & compose --quotient\n独立検証器 M* & 焦点平面商 Q*_F"]
  S4 --> S5["⑤ マージキュー合流\ncompose --merge\nk-並列干渉検査 & アダプタ自動合成"]
```

1. **コードを書く前の仕様曲率診断とリファクタリング損益分岐 $`K^*`$**：`archsig solve` と `diff --trajectory` が「現行設計のままパラメータ変更で吸収できるか、設計変更が必須か」を即答し、密結合箇所には中間インターフェース導入（ブローアップ）の**損益分岐変更回数 $`K^*`$**（「週 15 本の AI 機能追加なら 8 本目＝約 3.5 日で回収できる」）を具体的な数値で提示する。
2. **起動前の Conway 核ゼロ分割と「最小十分コンテキスト $`\mathcal{C}^*_T`$」配布**：エージェントを走らせる前に Conway 制限核がゼロになるよう共有枠を事前配分し、各エージェントにはリポジトリ全体ではなく、セパレータ上で外部の非公開状態を消去した **`2,000〜5,000` トークンの作業コンテキスト $`\mathcal{C}^*_T`$** だけを渡す。他モジュールの非公開実装が渡されないため、不要な密結合の混入が構造的に防がれる。
3. **実装ループ内の `< 1 ms` リアルタイムゲート・分割 `.archmap`・スナップショット局所ハンドル**：エージェントが関数を編集するたびに、パッチ局所疎 IR と Nice 木 Schur 補元が `< 1 ms` で大域 Law 違反を検出する。Hono 実測（[n1024 §3.5](n1024_archsig_v0_6_0_oss_empirical_insights.md)）で判明した並列 `git worktree` 間の Git 衝突と $`O(N^2)`$ `stale_handle` 連鎖を防ぐため、観測記録を PR／担当別の分割ファイル（`maps/*.archmap`）＋多親ダイヤモンド合流（`snapshot v3 extends v2_a, v2_b`）に対応させ、かつ各 PR ハンドルの有効性をグローバル `ir_digest` ではなく **基底スナップショットと影響範囲 Law スライスのみ** に束縛して `compose --rebase` で $`O(1)`$ 輸送する。
4. **独立な決定論的検証器 $`\mathfrak{M}^*`$ と「3 分で把握できる焦点平面商 $`\mathcal{Q}^*_F`$」**：同系 AI レビューを独立な根拠とみなさず、SHIGURE 代数核・Smith 標準形・自動導出 TLA+/TLC などの**独立な決定論的検証器 $`\mathfrak{M}^*`$** で盲点を補う。人間レビュアーは 1 万行の生 diff ではなく、その PR に関わるすべての障害と因果ループを無損失で残したまま**ノード数 7〜10 程度・辺交差ゼロの平面直並列図に縮約された焦点平面商 $`\mathcal{Q}^*_F`$**（Axum 実測では 46 対象・60 辺の非平面グラフを **10 クラスタ・11 辺・交差ゼロへ 4.6〜5.5 倍圧縮**しつつ PR `#3926` の非対称バグだけを自動分離）を見て 3 分で判断を下す。
5. **マージキューでの作用射 pushout と一般 $`k`$-並列アダプタ自動合成**：各 PR ハンドルを終点上書きではなく**作用射**（`+1` などの加算デルタや集合作用）として合成することで 2 本の `+1` PR が `2` に潰れる過小計上を防ぎ、合流直前に 2 本〜任意 $`k`$ 本並列の意味衝突（$`\check{H}^1`$・$`\mathrm{Tor}_1`$・$`\mathfrak{o}_k`$＋具体点での再評価）を検査して、単位換算や順序ガードで吸収できるずれにはグルーアダプタを自動合成し、予算や仕様が本当に矛盾する組だけを合流前に止める。

---

### 3.4 Scale III：大規模エンタープライズ・レガシー刷新・社会インフラ（50万行〜1,000万行+）

#### 現場が抱える「6 つの構造課題」（なぜ AI を導入してもリリース速度が上がらないのか）
1. **仕様書なき 20 年レガシーの複合暗黙ルール消失**：COBOL / PL/I / 初期 Java モノリスを AI でモダン言語へ翻訳させると、コード変換自体は短時間で終わるが、長年の改修に埋もれていた **「月末営業日＋経過利息の銀行丸め＋一部キャンセル時の手数料優先充当と端数調整記帳」** といった複合暗黙ルールが AI の一般化によって削ぎ落とされ、決算処理で不突合を起こす。
2. **無停止段階移行（Strangler Fig / Dual-Write）の切り戻し困難化**：24 時間稼働の基幹系では数年がかりの新旧並走（Dual-Write / CDC 非同期同期）が必須だが、移行途中の混在状態で会計不変条件が崩れるうえ、数週間後に重大障害が見つかっても **新系固有の履歴蓄積と丸め差のせいで旧 DB へ戻せず切り戻し不能（Point of No Return）** に陥る。
3. **マルチベンダー・複数部署間の 1 セント／Saga 高次統合障害**：各ベンダー・各部署の単体テストと 2 者間モック結合テストはすべて通過しているのに、3 者以上が絡む閉ループ上で二進浮動小数点・十進固定小数点・非同期 Saga 補償が絡み合い、結合テスト最終盤に 1 セントのずれが同時発生する。
4. **変更の影響範囲（Blast Radius）への懸念による 3 ヶ月の検証期間**：AI が 1 時間で書いた税率・手数料改定パッチに対し、「共有テーブルや夜間バッチ経由で融資審査や税務集計に一切波及しない」証明を出せないため、**全業務 3 万ケース・3 ヶ月の全量回帰テストと多段階の承認審査**が走り、開発速度の向上が相殺される。
5. **規制当局・監査法人・CISO への説明責任と「複数出力の突き合わせによる推論漏洩」**：金融検査や PCI-DSS / SOC2 / GDPR 監査に「プロンプトで指示した」は通用しない。とくに**各サービス単体は個人情報のマスキングを守っているのに、複数 API・監査ログ・社内 AI の RAG 文脈を突き合わせると特定属性や他テナント機密が推論漏洩するリスク**への機械的証明がない。
6. **有識者の定年退職と相関 AI 大量生成下の長期的な硬直化**：設計経緯を知る有識者の離脱と同時に AI パッチが大量流入し、形骸化したレビューの下で徐々に修正困難な硬直状態へ進行する。

#### SHIGURE v2 × ArchSig によるエンタープライズ刷新・監査パイプライン
- **暗黙 Law の機械発掘**：未使用フラグを Karoubi 分裂で切り離し、本番バッチログ・入出力履歴から Fliess–Hankel 最小実現と Macaulay 逆系を計算して暗黙の業務方程式を `candidate-law` として発掘し、解釈が割れる最小箇所だけを `plan-obs` で有識者への確認質問にする。
- **発注前のマルチベンダー最弱受入 `contract` 逆算**：外部ベンダーの内部状態系に対して Weil 制限を適用し、「ベンダーが内部をどう実装しても全体不変条件と端数整合が壊れない最小の受入検査基準」を発注仕様として事前配布する。
- **切り戻し保証付き Strangler Fig 移行計画**：一時ブリッジ資源のピークを有向カット幅 $`b_w^{\mathrm{dir}}(G, \preceq)`$ で抑えつつ、履歴蓄積や CDC 遅延があっても最終切り替え（Cutover）直前まで安全に旧系へロールバックできる補償ログ容量と移行順序を `compose --migrate` が算出する。
- **影響範囲の数学的分離と複数出力の集約漏洩監査**：影響範囲の外側（たとえば未変更の 42 モジュール・418 万行）では全 Law 評価が数学的に不変であることを証明し、3 ヶ月の全量回帰テストを影響範囲内だけの限定テストへ絞り込む。同時に出力・秘密保存核のコホモロジーが複数サービス・ログ・AI 文脈をまたぐ推論漏洩経路を検出し、最小サニタイザ挿入位置を特定する。
- **オフライン 1 コマンド検算の `.pcc` 監査証跡**：すべての PR とリリースに `archsig certify` が署名付き `.pcc` を発行し、監査担当者は自然言語の説明資料だけでなく `archsig certify --check` 1 コマンドで全根拠と未観測範囲を確定的に再検算できる。

---

### 3.5 現場課題から逆算して生まれた「8 つの新数学メカニズム」

Scale I〜III の現場解決を支える次の **8 つのメカニズム** は、個別アドホックな工夫ではなく、第I部（§2.2）の **Ariadne-$`\infty`$・Daedalus・Janus** から直接導かれる計算機構である。

#### ① 段階的な Law 導入（Gradual Lawfulness）：観測・未観測の開閉 Recollement と 4 軸の開世界精度空間 $`(\mathbb{G}, \sqsubseteq)`$
JavaScript から TypeScript へ少しずつ型を足していける段階的型付け（Gradual Typing）のアーキテクチャ高次トポス版である。システム全体の状態を次の 4 つの軸で表す。
```math
\mathcal{G} = \bigl((X_0, \mathcal{F}_{\mathrm{exh}}),\ P,\ (\mathcal{L}, S),\ \mathcal{K}\bigr)
```
- $`(X_0, \mathcal{F}_{\mathrm{exh}})`$：今わかっている開世界の要素集合と、「ここだけは漏れなく列挙済み（`complete`）」と宣言した網羅ファイバー族
- $`P`$：未観測箇所を自由変数として残した部分観測（ArchMap）
- $`(\mathcal{L}, S)`$：今適用している Law の集合と、変更してよい許可範囲 $`S`$
- $`\mathcal{K}`$：許容する残差（ずれ）の錐（試作モード $`\mathcal{K} = E`$ ⊇ 移行・許容誤差モード $`\mathcal{K}_\tau`$ ⊇ 厳密ゼロモード $`\mathcal{K} = \{0\}`$）

**Janus** の開閉 Recollement $`(\mathcal{U}_{\mathrm{obs}} \hookrightarrow \mathcal{X} \hookleftarrow \mathcal{Z}_{\mathrm{unobs}})`$ の Fracture ホモトピー引き戻し正方形から、「後から Law や観測を足しても前の確定判断が覆らない」**段階的単調保証**が従う。
1. **未規定領域のゼロノイズ分離**：選んだ Law の影響範囲の外側では Fracture 正方形が大域切断の直積 $`B_{\mathrm{law}} \times U_{\mathrm{free}}`$ へ分解するため、残り 95% の未観測コードを自由に書き換えても偽陽性アラートは出ない。
2. **開世界における三値判定の分離（`complete` の必要十分性）**：観測済み開部分トポスからの左随伴延長 $`j_{\mathrm{obs},!}`$ は単射を保つため、確定した具体的な違反例（`refuted`）は開世界が後から拡大しても無条件に保存される。逆に全称成立（`established`）が大域へ持ち上がるのは、Fracture 正方形の未観測閉因子が可縮（$`\mathcal{Z}_{\mathrm{unobs}} \cap F = \varnothing`$、すなわち `complete` 宣言済みファイバー）であるときに限られ、未網羅ファイバーは自動的に未決（`undetermined`）とされる。
3. **局所の不能証拠の大域保存**：全体の 5% しかモデル化していない閉じた部分であっても、双対鎖余層上の局所不能証拠は $`j_{\mathrm{obs},!}`$ 零延長によって残り 95% の追加観測後もそのまま有効な大域不能証拠であり続ける。

#### ② 標準雛形の引き戻しと、少数例からの「対話による Law の確定（能動抽出）」
「Law を固定して未知のバグ箇所を最小観測で当てる」SHIGURE 論文の逆問題として、**「標準雛形と数個の OK / NG 具体例 $`(E^+, E^-)`$ から、最小回数の二択質問で未知の Law を確定させる」** 理論を作る。
- **複数プリセット合成の導来交差切り分け**：予約雛形とクーポン雛形を同時に当てはめたとき、共有基底上の導来テンソル交差を使って、① 直接矛盾している箇所（トレードオフ選択へ）、② 質問ゼロで一意に決まる箇所（自動結合）、③ 複数の業務ルールがあり得る「未決定の分岐」（二択質問へ）、④ パラメータを少し動かすと解が消える重複依存（警告へ）の 4 つに分類する。
- **非代数閉環でも成立するバージョン空間**：現実の型（ブール $`\mathbb{F}_2`$、有理数 $`\mathbb{Q}`$、整数 $`\mathbb{Z}`$）では代数閉体の零点定理（Nullstellensatz）が成り立たない（たとえば $`\mathbb{Q}`$ 上で $`x^2+y^2=0`$ と $`x=y=0`$ が同じ 1 点になったり、$`\mathbb{F}_2`$ で $`x^2+x=0`$ が恒等的に消えたりする）。そこで候補空間を「実際に到達可能な許容点上の評価」で閉じた **$`k`$-点閉イデアル束** に制限することで、有限回の二択質問で確実に収束させ、人間の選んだ例どうしが自己矛盾したときも最小の衝突ペアを即座に指摘できる。1 時点の状態だけでは見分けられない違いは、**「ボタン 2 連打や実行順序の入れ替え」という短い操作列の質問**へ自動昇格させる。

#### ③ AI の報酬ハッキング・過学習パッチを見抜く 5 つの代数・導来不変量
Medusa での敵対的パッチ実測（[n1024 §3.1](n1024_archsig_v0_6_0_oss_empirical_insights.md)）では、現行 v0.6.0 に対して ① `--locked` 下での `.law` 緩和（`== 0` → `<= 1`）、② `diff` での `complete` 網羅宣言削除、③ `try-catch` で `state = SwallowedError` に逃がして `when` ガード該当組を `0` 件化する握り潰し、④ ゼロ埋めモック（`0 == 0`）と 1 品目データへの差し替えが、いずれも `established` / `invariant_fixed` としてすり抜けることが確認された（さらに Medusa 本番コード自体に 1 セント誤差を `0` に見せる余核ラッパー `pending_difference` が実在した）。「テストが通過した」パッチが本来のバグ修正なのか見かけ上の退化修正なのかを、正当なリファクタリングへの誤検知なしで次の **5 つの不変量** から機械判定する。
1. **`.law` ダイジェスト固定と必須 Law の緩和検出 $`\delta_{\mathrm{cap}} > 0`$**：`archsig.lock` と `.pcc` に `law_digest`・`ir_digest` を暗号学的に束縛して無断の `.law` 変更を即座に遮断し、テストのアサーション削除や許容誤差の拡大を「有効状態スキームの禁止領域への拡大」として捕捉する（あわせて `diff`・`triage` でも `verify` と同一の `complete` Recollement 網羅検査を強制する）。
2. **保護観測軸での導来余接ファイバー次元増加 $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}})`$ と `witness required` 非退化条件**：内部実装の隠蔽（正当なカプセル化）と区別するため、`.law` で保護された公開観測軸の上で **Janus** の導来引き戻しファイバー次元差 $`\Delta s_{\mathrm{deg}}(y) = \dim H^{-1}(\mathbf{L}\iota_y^*\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}) - s_{\mathrm{gen}}`$ と非退化存在条件（`witness required`）を検査する。これにより、古典 Kähler 微分の $`\mathrm{Tor}_1^A(\Omega^1, \kappa(y)) = 0`$ が見逃す余分な退化成分（$`tz=0`$ の $`y=(0,1)`$）や 1 変数摂動を素通りする 2 乗退化 $`F \in I_{\mathrm{deg}}^2`$（ゼロ埋めモック `0 == 0`）を初回混入時点で確実に検出する。
3. **非全射層射の 2 段短完全列によるコホモロジー消滅の 3 分類**：新しいフラグやラッパーを追加したときの係数層射 $`\tau_*: \mathcal{F}_t \to \mathcal{F}_{t+1}`$ を核 $`\mathcal{K}^{\ker}_\tau`$・像 $`\mathcal{I}_\tau`$・余核 $`\mathcal{C}^{\mathrm{cok}}_\tau`$ に分解すると、「パッチ前にあった不整合 $`[\omega_t] \neq 0`$ がパッチ後に消えた理由」が次の **3 つに完全分離**される。
   - **(i) 本来の修復（元の層における消滅）**：保護軸も検証該当組数も減らさず、許可範囲内の修正で解消した。
   - **(ii) 核層への吸収（例外等の握り潰し）**：不整合が起きていた観測経路そのものを `catch {}` や状態退避（`when` 該当組 `1 → 0` 件への自明化）で核層 $`\mathcal{K}^{\ker}_\tau`$ に落として見えなくした。
   - **(iii) 余核層の連結準同型による相殺（外側ラッパー隠蔽）**：内部（像 $`\mathcal{I}_\tau`$）では不整合が残っているのに、外側に新設した既定値・補正ラッパー（$`\mathcal{C}^{\mathrm{cok}}_\tau`$）の連結準同型像で外見上ゼロに相殺した。
4. **充足軌跡スキームの準素分解による「1 点ハードコード過学習」検知**：違反ではなく「どこで Law を満たしているか」の充足スキーム $`\mathcal{S}_{\mathrm{sat}}(f)`$ を準素分解すると、`if (x == 100) return 900;` や割り切れる 1 品目データだけへの縮小パッチは、入力空間全体より次元の低い**テスト点だけに張り付いた孤立準素成分**（有限離散型では対象数減少や分岐数の異常増加）として検出される。
5. **双対数ジェット（`--dual-probe` / `diff --tangent-diff`）による「2 分割 PR における未起動の潜在依存経路」の事前遮断**：手品と擬態の実験（[n1025 §2.1](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）で実証されたとおり、`0` 初期化された未起動のシフト経路だけを先に組み込む分割 PR #1 は具体的な実行テストを通過し続けるが、双対数環 $`k[\varepsilon]/(\varepsilon^2)`$ 上の余接引き戻しは起動トリガーが別 PR #2 で入る前の段階で保護変数への潜在依存とホップ数を確実に捕捉する。

#### ④ 人間の認知負債を解く「3 分で把握できる焦点平面商 $`\mathcal{Q}^*_F`$」と最小画面ツアー
すでに Lean で検証済みの重要な不可能性定理がある。**「どんな変更箇所・どんな Law に対しても、すべての不整合 $`H^1`$ を落とさずに保存する『単一の万能な最粗アーキテクチャ俯瞰図』は、わずか 3 頂点の三角形モデルですら数学的に存在しない（一様安全粗視化の不可能性）」**。

だからこそ発想を転換し、**「いま人間が判断しようとしている 1 つの焦点 $`F`$（目の前の PR や本番障害の影響範囲）に相対化した最粗の図」** を毎回オンデマンドで合成する。
- 多責務の巨大モジュールを仮想的な公開単位（Karoubi 冪等分裂 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$）で「今回の焦点に関わる部分」と「無関係な背景」に射影分割し、背景連結成分を単一要約ノードへ縮約する商射 $`p_F`$ に沿って **Leray 導来順像 $`\mathcal{Q}^*_F := \mathbf{R}p_{F*}\mathcal{F}`$** を取る。
- こうして、その PR に関わるすべてのコホモロジー障害・整数ねじれ・離散仕様曲率を **無損失（Leray 同値により偽陽性も隠れた見落としもゼロ）** で保ったまま、人間の短期記憶に収まる **有効ノード数 7 以下・木幅 2 以下（辺交差ゼロで平面に描ける直並列ブロック図）の焦点平面商 $`\mathcal{Q}^*_F`$** を Nice 木分解上の FPT 線形時間 DP で構成する。
- もし対象変更が 4 者以上の複雑な網目結合（$`K_4`$ マイナー以上、木幅 $`\ge 3`$）を含んでいて 1 枚の平面図に収まらない場合は、**依存辺を省略して簡略化することを禁止**し、余単体的 Mayer–Vietoris 降下完全列を使って「各ページがノード 7 以下・平面図になる**最小枚数のガイド付き画面ツアー**（ページ間の引き継ぎ変数は連結準同型像）」へ無損失分解する。

#### ⑤ 並列 AI のコンテキスト肥大化を防ぐ「極小セパレータ上の導来順像文脈 $`\mathcal{C}^*_T`$」
人間向けのマクロな縮約図 $`\mathcal{Q}^*_F`$ と Alexandrov 空間 Recollement の下で左右双対になるのが、100 並列の各 AI エージェントに渡すミクロな作業文脈 $`\mathcal{C}^*_T`$ である。
- §2.2 III.1 で見たとおり、外部モジュールの非公開整数変数 $`z`$ を素朴な Zariski 多項式消去で落とすと「公開変数 $`x`$ の偶奇・剰余条件」まで消えてしまい、マージ時に整数不整合を起こす。これに対し **Janus** の制限導来順像複体 $`\mathcal{C}^*_T := i_T^*\mathbf{R}j_{\mathrm{ext},*}\mathcal{K}_{\mathrm{ext}}`$ は極小セパレータ $`\Sigma_\partial`$ 上に自動局在しつつ、$`H^2(\mathcal{C}^*_T)`$ の $`\mathrm{Ext}^1_{\mathbb{Z}}`$ ねじれとして Smith 標準形の剰余合同条件（$`x \equiv 0 \pmod{d_k}`$）をすべて保持する。
- これにより、リポジトリが 1,000 万行になっても各エージェントに渡す文脈サイズは **`2,000〜5,000` トークン程度の定数オーダー**に収まり、そこで作った局所解は確実に全体へ持ち上がる。しかも **Daedalus** の計量普遍平坦性定理により、**「有効セパレータが 0-切断・相対接空間零・単一連結成分であり、かつ単模 SNF で外部の非公開実装を分離していること」と、「別ブランチで外部モジュールが内部リファクタリングを行っても衝突ゼロ・調整なしで合流できること」が必要十分同値として成立**する。

#### ⑥ 「単独では安全、合わせると漏れる」を捉える出力・秘密保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 情報流コホモロジー
各マイクロサービス単体は個人情報をマスクしているのに、API レスポンス・監査ログ・社内 AI のプロンプト文脈を突き合わせると機密情報 $`\delta h`$ が推論できてしまう（Safe Alone, Leaky Together）現象を捉える。OpenFGA の `Check` と `ReadChanges` を用いた実測（[n1024 §3.2](n1024_archsig_v0_6_0_oss_empirical_insights.md)）でも、公開十分性を検査する現行 v0.6.0 の `expose` / `check-fibers` は**判定の向きが情報秘匿監査とは逆**になっており（秘密を守る単独エンドポイントに「不足項目を公開せよ」と助言し、2 つ合わせて秘密が漏洩した状態に `established` を返す）、かつスナップショット内の具体的な実例対に依存するため反事実状態の記号的探索ができなかった。
- 単純に出力がゼロになる変換群層 $`\mathscr{K}_\ell`$ でコホモロジーを取ると、局所マスクの差が余微分像に吸収されてゼロになってしまう（§2.2 III の $`\mathbb{F}_2`$ ワンタイムパッド反例）。そこで局所持ち上げ可能な変位層 $`\mathscr{H}_\ell^{\mathrm{loc}} = \mathrm{im}^{\mathrm{sh}}(\tilde{\pi}_H)`$ への有効全射のホモトピーファイバーとして「機密も公開出力もともに不変に保つ**出力・秘密保存核の群スタック $`\mathscr{N}_\ell := \mathrm{hofib}(\mathscr{K}_\ell \twoheadrightarrow \mathscr{H}_\ell^{\mathrm{loc}})`$**」を記号的に切り出す。すると複数出力の集約で機密が推論漏洩する必要十分条件が、Giraud–Lurie 接続写像による **$`\partial_{\mathrm{leak}}(h) \neq * \in H^1_\infty(\mathcal{X}; \mathscr{N}_\ell)`$（線形化層では $`\check{H}^1(\mathcal{U}, \mathcal{N}_\ell)`$ の非零類）** として特徴づけられ、その Ariadne-$`\infty`$ 双対から「どの相関 ID やログ項目に最小のサニタイザを入れれば推論経路を遮断できるか」が全列挙できる。

#### ⑦ `PutPut` が成り立たない段階移行を支える「観測同値関係による局所化 $`\mathbb{D}(\mathcal{M}/\mathcal{L})[W_{\mathrm{obs}}^{-1}]`$」
数年がかりの Strangler Fig 移行（新旧 DB の Dual-Write や CDC 非同期同期）では、イベント履歴が単調に蓄積し新旧の丸め精度も異なるため、古典的な双方向レンズ理論の `PutPut` 公理は成り立たない。実際に Hono の認証移行（`HS256` → `some(jwk, jwt)` 並走ブリッジでの非対称 `kid` トークン蓄積 → 旧系切り戻し）を検証した実測（[n1024 §3.5](n1024_archsig_v0_6_0_oss_empirical_insights.md)）でも、順方向到達性だけを見る現行 v0.6.0 の `compose --migrate` は切り戻し破綻を見逃して偽の `established` を返した一方、引き戻しイデアル閉包（`safe_scheme`）は $`m_0 = 2`$ でこのヒステリシス破綻を即座に捕捉した。
- そこで **Daedalus** の進化二重圏において、「現在の業務観測だけでなく、**旧システムのあらゆる後続操作語 $`w \in \Sigma_{\mathrm{old}}^*`$ を実行しても観測結果が一致する操作語に関する観測同値関係 $`R_{\mathrm{obs}}`$（数学本文 第9章 9.1節）**」を Law から導出し、ファイバー局所化 $`\mathbb{D}(\mathcal{M}/\mathcal{L})[W_{\mathrm{obs}}^{-1}]`$ 上で撤去後ヒステリシス 2-セル $`\mathcal{H}_{m_{\le i}, r_i}`$ の可逆性を判定する。
- これにより、① 切り戻し後の後続運用まで含めて壊れない条件（2 段 `safe_scheme` による全遷移列にわたる目標到達可能性 $`\mathrm{AG}\,\mathrm{EF}`$）、② 新系が情報を丸める場合にブリッジ側が保持すべき**最小補償ログ容量 $`\sup_y \log_2 \lvert \mathrm{fwd}^{-1}(y)/R_{\mathrm{obs}} \rvert`$**、③ 非同期 CDC の遅延窓と、無向カット幅ではなく **`after` 先行順序の順序イデアル上で測った有向順序制約下のカット幅（一時資源の最小必要数 $`k^*`$、[n1025 §2.5](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）** の制約下で、一時デュアルライト接続や DB コネクションプールを枯渇させず最終切り替え（Cutover）までロールバック可能性を維持する移行スケジュールが計算できる。

#### ⑧ Proof-Carrying Change（`.pcc`）と 3 ビュー決定論的逆翻訳
AI が提出する PR を「単なる文字列 diff」から「数学的な根拠証跡を添付した変更オブジェクト」へ進化させるため、5 段の依存一般化代数理論（GAT）$`\mathbb{G}_{\mathrm{PCC}}`$ を構成する。
- AI 側の重い探索ソルバと、ArchSig 内の小さな検証カーネルを完全に分離する。検証カーネルはリポジトリ全体を再走査せず、添付された `.pcc` の多項式恒等式・疎行列・有理 $`LDL^\top`$ 証明書を局所検算するだけで、① Law の維持、② 影響範囲外の 99% のコードへの影響ゼロ、③ 見かけ上の退化修正でないことを数ミリ秒で確認する。影響範囲と変更範囲が交わらない並列 PR どうしは、再計算ゼロでそのまま並列合成（$`\boxplus`$）できる。
- さらに内部の幾何学的根拠データ（`GeometricWitnessIR`）と `.pcc` は情報落ちゼロで 1 対 1 に対応し、そこから **LLM の要約を一切挟まない決定論的レンダラ**が「バイブコーダー向け」「AI エージェント向け」「監査担当者向け」の 3 つのビューを同時に出力する。

---

### 3.6 単一ツール ArchSig v0.7.0 の設計・3 ビュー出力実例・Day 1 → Year 10 成長表

#### (1) 簡潔さを維持した 4 ファイル・16+1 コマンド体系
FieldSig を廃止して進化・組織・情報流・段階導入をすべて統合しても、[ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md)が確立した **「専用 DSL を乱立させない」「入力に結論を混ぜない」** という設計原則は崩さない。

- **ファイルは一貫して 4 種類（＋スナップショット到達可能・Law 束縛型の鮮度ロック `archsig.lock`）だけ**：
  1. `*.atoms`：共通の語彙・型・多段 `owned by` 階層・所有権／線形資産タグ・算術環タグ・セキュリティ格付け束の定義。
  2. `*.law`：**現行の 7 つの直交プリミティブ（`view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration`）をそのまま維持**し、8 個目のトップレベル構文は増やさない（情報流秘匿格付けは `expose` の `level` / `protects`、切り戻し保証は `migration` の `rollback`、変更コストは `change` の `cost`、非退化存在条件は `invariant` の `witness required` 修飾として収め、式レベルで有限閉包グラフ上の到達可能性 `reachable<Arrow>(u, v)`、疎写像 `Map.get(k)`、集合濃度 `card(s)`、量子化埋め込み `to_q(z: Z): Q`、および内部辺収縮 `contract` を備える）。
  3. `*.archmap`（単一ファイルまたは並列無衝突の `maps/*.archmap` 分割）：由来（`static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted`）つきの観測事実・操作トレース・担当関係・**版付き Law ファイバー束縛と多親ダイヤモンド合流（`snapshot v3 extends v2_a, v2_b`）** を持つ時系列スナップショット（判定結果の直接書き込みは型検査で拒否し、`archsig fmt` は `//` コメントと複数行論理式の可読性を完全保持する）。また `archsig.lock` は **`*.law` ダイジェストを固定**するとともに、ファイル削除コミットで過去履歴が現行検証を塞がないよう**対象スナップショットから到達可能な `origin` のみ**を鮮度検査する。
  4. `*.pcc`：`archsig certify` が出力する、**作用射（加算デルタ等）とスナップショット局所ダイジェスト**を保持したオフライン検算可能な変更証明書（他ブランチの追記で `stale_handle` 失効を起こさず、`compose --rebase` で $`O(1)`$ 輸送できる）。
- **CLI も現行 16 コマンドの骨格を維持し、新設は `certify` の 1 コマンドのみ**：
  - 能動 Law 抽出・非可換テスト入力合成・非公開情報を漏らさない原因特定・候補 Law／ブローアップ提案・負債追加コスト選別 → `plan-obs`（`--crystallize` / `--synthesize-probe` / `--privacy-preserving`） / `solve`（`--propose-law` / `--suggest-blowup` / `--siphon-safe` / `--dual-invariants`） / `triage --debt-interest`
  - 雛形引き戻し・焦点平面商・AI 最小文脈・有向カット幅可逆移行・高次作用マージ・リベース → `compose`（`--pullback` / `--quotient` / `--context` / `--migrate` / `--merge` / `--rebase`）
  - アンカー粒度影響抽出・退化修正＆余接ジェット依存＆抽象化投資対効果の監査・進化曲率・硬直化・損益分岐 $`K^*`$ → `diff`（`--impact` / `--audit-patch` / `--tangent-diff` / `--abstraction-roi` / `--preserve-req-cone` / `--trajectory v1..vk`）
  - 複数出力の情報流監査・2 操作非可換検査・退化モック導来階数監査・サイフォン検出・双対数による未起動の潜在依存経路＆非有界到達不能化防止（$`\mathrm{AG}\,\mathrm{EF}`$）・鮮度ロック再束縛と最小サニタイザ導出 → `verify`（`--info-flow` / `--commute` / `--audit-mock-rank` / `--siphons` / `--all-words --dual-probe` / `--all-words --reach-forever`） / `lock`（`--rehash-schema` / `--prune-orphans`） / `solve --sanitize`
  - `.pcc` 証明書の発行と独立検算 → **`archsig certify`** / **`archsig certify --check <file.pcc>`**

#### (2) 具体例：同じ 1 つの幾何学的根拠から出力される「ハルシネーションゼロの 3 ビュー」
たとえば EC アプリで **「999 円の注文（10% 割引クーポン適用）に対し、注文キャンセルとクーポン返金が同時に走ると端数の 1 円が消える」** という不整合（Foata 交換子 $`-1`$ 円 ＋ 奇数金額での整数ねじれ ＋ 決済公開 API 凍結下の不能証拠）が見つかったとする。ArchSig v0.7.0 は同じ内部ハンドル `h_9c4e` から、相手に合わせて次の 3 つの出力を決定論的に生成する。

**【View ① バイブコーダー・PM 向けビュー（`--format human`：意思決定の二択カード）】**
> **検出された問題：キャンセルとクーポン返金の順序で「1 円」が消えるケースがあります**
> - **再現ケース**：**999 円**の注文（10% 割引クーポン適用）に対し、「注文キャンセル」と「クーポン返金」が同時に走ると、実行順によって返金合計が **998 円** になり、**1 円がどこにも戻らず消滅**します。
> - **なぜ今の範囲だけでは直せないか**：決済 API の公開フォーマットを固定したままクーポン処理の中だけを書き換えても、奇数金額の端数（1 円）の行き先がないため解消できません。
> - **どちらのルールを採用しますか？（選ぶだけで AI が修正します）**
>   - **[選択肢 A] 順序を固定する**：「注文キャンセル完了後」にしかクーポン返金を走らせず、元の支払額（999 円）を一括返還する（変更：`order.ts` と `coupon.ts` の連携 1 箇所）
>   - **[選択肢 B] 端数調整勘定を使う**：同時実行を許したまま、1 円の差額を店舗側の端数調整プールで吸収する（変更：`ledger.ts` の勘定ルール追加）

**【View ② AI コーディングエージェント向けビュー（`--format agent`：人間が選択肢 A を選んだ瞬間の確定修復指示）】**
```text
[ARCHSIG REPAIR DIRECTIVE: handle=h_9c4e#A]
1. EDITABLE_SCOPE (変更許可範囲 — これ以外のファイル編集を禁止):
   - src/order/cancel.ts:L84-L109 (Order.cancel_hook)
   - src/coupon/refund.ts:L51-L73 (Coupon.refund_entry)
2. FROZEN_INTERFACES (凍結された共有インターフェース — 変更時は lock 検査で即却下):
   - src/payment/public_api.ts:L12-L48 (Payment.expose_settlement)
   - src/ledger/schema.ts:L1-L60
3. REQUIRED_CONSTRAINTS (満たすべき条件と必須回帰テスト入力):
   - Guard ordering: `Coupon.refund_entry` must require `order.status == CANCELLED_LOCKED`
     so Foata commutator delta(cancel, refund) == 0.
   - Conservation over Z: `refunded_cash + restored_coupon_value == original_paid_total`.
   - Mandatory regression test:
     * Input: { total: 999, discount_rate: 10, triggers: [cancel, refund] both orders }
       -> Expected output: 999 (diff == 0).
4. COMPLETION_GATE:
   Run `archsig record --snapshot post_fix` && `archsig verify --on h_9c4e#A`.
```

**【View ③ エンタープライズ監査官・アーキテクト向けビュー（`--format pcc`：変更監査・影響ゼロ証明書）】**
> **Proof-Carrying Change 証明書（`h_9c4e#A.pcc`）**
> - **保証ステータス**：`established`（`MoneyConservation` Law 族・整数環 $`\mathbb{Z}`$・残差錐 $`\mathcal{K} = \{0\}`$ において成立、小カーネル独立再検算 `verified = true`）
> - **未変更領域への影響ゼロ証明**：影響範囲の外側にある `Payment.expose_settlement`、`Auth.*`、`Inventory.*`、`TaxReport.*`（**計 42 モジュール / 418,200 行**）は、今回の変更に対して数学的に意味的影響がゼロ（回帰テスト不要）であることが証明された。
> - **進化・退化監査**：力の型 = `repair`、新規障害注入 = `0`、解消障害 = `1`、見かけ上の退化修正監査 `audit_patch = clean`（握り潰し核 $`\mathcal{K}^{\ker}_\tau = 0`$・ラッパー隠蔽余核 $`\mathcal{C}^{\mathrm{cok}}_\tau = 0`$）。
> - **前提と根拠内訳**：`static_analysis: 14`, `human_adopted: 1 (Option A)`, `unverified llm_candidate: 0`。

#### (3) Day 1（500行）から Year 10（500万行）への一気通貫ライフサイクル

| 成長段階 | 開発体制 | 精度空間の位置 | 4 ファイルの姿 | 裏で主役になる数学 | 人間と AI の開発体験 |
| --- | --- | --- | --- | --- | --- |
| **Day 1**<br>（500行） | 1人＋AI<br>（バイブ開発） | $`\bot_{\mathrm{vibe}}`$ 付近<br>（5%観測・Law 0→1本） | `.law` 0 行から雛形引き戻しで数行へ。`plan-obs` 誘導の LLM 焦点読解のみ（外部解析器ゼロ） | 影響範囲外ゼロノイズ・能動 Law 抽出・退化修正遮断 | 設定ゼロ・数学ゼロ。二択カードに 2 回答えるだけで二重課金と 1 円消失を週末のうちに防止 |
| **Month 6**<br>（5万行） | 5人＋20並列AI<br>（急成長SaaS） | コア 30% 観測・Law 15本<br>コア厳密 / UI 自由 | PR 別の分割 `maps/*.archmap` と設計決定分離。軽量 `.pcc` | Conway 核ゼロ分割・最小文脈 $`\mathcal{C}^*_T`$・`<1ms` 木分解・損益分岐 $`K^*`$ | 20 並列 PR の意味衝突を合流前に阻止。スパゲッティ化 1 歩手前で「3.5 日で元が取れる分割箇所」を提案 |
| **Year 3**<br>（50万行） | 40人＋100並列AI<br>（多言語・複数チーム） | 65% 観測・モジュール `expose` と観測同値許容 | 言語横断 `.atoms`、複数情報源の競合解決、段階移行計画 | 焦点平面商 $`\mathcal{Q}^*_F`$・独立検証器 $`\mathfrak{M}^*`$・可逆移行 $`R_{\mathrm{obs}}`$ | 誰も 50 万行を全読せず、3 分で把握できる平面図で障害と大型 PR を統治。無停止・切り戻し保証付きでサービス分割 |
| **Year 10**<br>（500万行） | 300人＋数千AI<br>（規制基幹＋新規R&D） | **同一モノレポで基幹 $`\top_{\mathrm{mc}}`$ と新規 R&D $`\bot_{\mathrm{vibe}}`$ が隔離同居** | 基幹は厳密 `.pcc`＋TLA+ 連携、R&D は `.law` 0 行で高速試作 | 影響範囲外ゼロ影響証明・Weil 制限ベンダー `contract`・集約漏洩 $`\check{H}^1`$ | 1 万行の AI 改修を「490 万行への影響ゼロ証明書」で即日リリース。金融・セキュリティ監査を 1 コマンド検算で通過 |

#### (4) 現場効果を検証するための実証仮説（H6〜H9）
数学定理と現場の生産性仮説を混同しないよう、第II部の実践主張は明確な反証条件つきの実証仮説として検証していく（SFT 付録B の H1〜H5 に続く連番）。
- **H6（バイブ開発の破綻抑止）**：10〜20 ターンの機能追加（予約×割引×決済題材）において、裏で ArchSig（4 層観測＋仕様確定の二択＋退化修正遮断）を動かした群は、素の AI コーディング群に比べ、人間への質問が平均 5 問以下に収まりつつ、二重課金・テナント漏れ・例外握り潰しバグの残存率が有意に下がる（*反証条件*：質問過多で離脱率が上がる、またはバグ残存率に差が出ない）。
- **H7（焦点平面商 $`\mathcal{Q}^*_F`$ による人間統治の回復）**：10 万行超の AI 主導リポジトリでの障害特定・影響判定において、$`\mathcal{Q}^*_F`$ を提示された群は、生コード＋RAG チャット群に比べ、3 分以内のモジュール間相互作用の特定正解率が有意に高い（*反証条件*：正解率・所要時間に差がない、または商の計算が対話時間を超える）。
- **H8（最小文脈 $`\mathcal{C}^*_T`$ によるコンテキスト圧縮と並列合流）**：同一モデル・20 並列タスク群において、$`\mathcal{C}^*_T`$ だけを渡したスウォームは、リポジトリ全探索／RAG スウォームに比べ、消費トークンが減り、他モジュールの非公開実装への勝手な依存注入がゼロになり、マージ後のリバート率が有意に下がる（*反証条件*：局所タスク解決率が劣化する、またはリバート率に差が出ない）。
- **H9（`.pcc` の影響範囲証明と $`R_{\mathrm{obs}}`$ による大企業回帰テスト圧縮）**：50 万行超の多言語マイクロサービス／レガシー並走題材において、`.pcc` の影響範囲外不変証明と補償ログ検査により、回帰テスト対象を全量の 1/10 以下へ絞り込みつつ、影響範囲外の退行バグ見逃しゼロと任意中間段からの無損失ロールバックを達成する（*反証条件*：未モデル化の暗黙経路で影響範囲外の退行が起きる、または共有テーブル過密で影響範囲が全体の 80% 以上に広がり圧縮効果が出ない）。

---

## 4. 第III部：アカデミアにおける立ち位置 —— 50 年の 3 大断絶を架橋する独自の体系

### 4.1 なぜ類似研究がほぼ存在しない独自の立ち位置なのか

SHIGURE v2 と ArchSig v0.7.0 をソフトウェア工学・プログラミング言語・形式手法・応用圏論・純粋数学の地図の上に置いたとき、直接の類似研究がほぼ見当たらない独自の立ち位置になる理由は、個別機能をたくさん足したからではない。過去半世紀にわたって研究コミュニティを分断してきた **3 つの歴史的な断絶** を、「Atom と Law から生成される **高次トポス × $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 導来スタック幾何** と、その上の **$`(\infty,2)`$-Lax 進化幾何**」という **単一の数学的対象** で同時に橋渡ししたからである。

```mermaid
flowchart TD
  subgraph Old["過去50年の隣接7分野（3つの断絶で分断されていた研究領域）"]
    direction LR
    G1["静的形式手法・PL・双方向変換\n(Alloy / TLA+ / 抽象解釈 / Iris / Lenses)\n・厳密だが1候補の順方向検査が中心\n・点集合モデルのため冪零や変形が消える\n・時間・組織・投資対効果・段階導入がない"]
    G2["応用圏論・1-層意味論\n(Institutions / Spivak / Abramsky / Young 26)\n・貼り合わせ H0 と線形化 H1 まで到達\n・集合値 / 束値 / F2階数にとどまり\n  範囲相対∞-降下・Zねじれ・導来修復がない"]
    G3["経験的進化論・MSR・AI4SE\n(Lehman / Conway / DSM / SWE-bench)\n・時間・負債・組織・自律AIを扱うが\n  コードの意味幾何を持たず統計相関と\n  有限テスト通過 (過学習に無防備) に頼る"]
  end

  subgraph Chasms["50年間越えられなかった3つの断絶"]
    C1["断絶①【存在論】Tarski的な点集合 V(I)・1-前層  vs  高次トポス・Ani(CAlg_Z) 導来スタック・算術幾何"]
    C2["断絶②【推論方向】1候補の Yes/No 検査  vs  Ariadne-∞ と Janus が結ぶ全工程の双対計算体系"]
    C3["断絶③【時間と統治】無時間・無主体の静的形式論  vs  Daedalus 離散曲率 F_∇・導来ブローアップ K*・変更証明書 .pcc"]
  end

  subgraph Peak["SHIGURE v2 × ArchSig v0.7.0"]
    P["高次トポス × 算術導来代数幾何 ＋ 時間・組織・統治の進化力学（統合SFT）\nDay 1 (Law 0本 ⊥_vibe) から Year 10 (Lean証明基盤 + .pcc監査 ⊤_mc) までを単一エンジンで計算"]
  end

  G1 --> C1
  G2 --> C2
  G3 --> C3
  C1 --> Peak
  C2 --> Peak
  C3 --> Peak
```

1. **断絶①【存在論の断絶】：Tarski 的な「点集合・1-前層」から Grothendieck–Lurie 的な「高次トポス・$`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 導来スタック・算術幾何」へ**
   従来の形式手法（TLA+, Alloy）、静的解析、SAT/SMT 自動修復、集合値の応用圏論はすべて、仕様充足を「今の状態が正しい状態の集合 $`V(I)`$ に入っているか」という点集合や 1-前層の問題に還元してきた。しかし方程式のイデアルと対称性を点集合 $`V(I)`$ へ射影した瞬間に、開発と監査に決定的な 5 つの構造情報が消滅する。すなわち、① **冪零元と二次精錬**（具体実行を素通りする未起動の潜在依存経路を捉える双対数 $`k[\varepsilon]/(\varepsilon^2)`$ と、不正変位を次数 $`\nu=2`$ で阻止する Hasse–Schmidt 二次形式 $`Q_\omega`$）、② **導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$**（古典 $`\Omega^1`$ の $`\mathrm{Tor}_1`$ が見逃す余分な退化成分や $`I_{\mathrm{deg}}^2`$ ゼロ埋めモックの検出）、③ **準素成分の次元差**（普遍ルール充足と 1 点ハードコード過学習の分離）、④ **高次対称性**（商スタック `[X/G]`・Peiffer 2-groupoid・$`C_2`$-ホモトピー不動点）、⑤ **整数 $`\mathbb{Z}`$ 上の素数冪ねじれと離散 Arakelov 高さ**（体上では消える $`2^2`$-ねじれ・SNF 合同・必要ビット幅）である。既存研究がこれらを一貫して扱えなかったのはアルゴリズムが足りなかったからではなく、最初の集合論的モデルが情報を捨てていたからである。
2. **断絶②【推論方向の断絶】：「1 候補の合否判定」から「Ariadne-$`\infty`$ と Janus が結ぶ双対的な計算体系」へ**
   従来は検証・バグ局所化・テスト生成・仕様マイニング・マイグレーションが別々のツールと別々の表現で研究されてきたため、前の工程で得た知見を次の工程へ持ち越せなかった（SHIGURE 論文の Geth 実験で直接流用が 1 / 3,870 件だったとおり）。SHIGURE v2 は全工程を同じ高次・導来モジュライ空間上の双対演算として閉じるため、**候補閉包上の単一印付き表現 $`\mathcal{I}_i^\infty`$ から全 $`2^{\lvert\mathsf{E}\rvert}`$ 変更範囲の修復と最小問い合わせ（$`+r_{\mathrm{tor}}`$ の単因子増加を含む）が一括復元され、開・閉 Recollement の左右随伴がそのまま人間の焦点平面商 $`\mathcal{Q}^*_F \leftrightarrow`$ AI の最小セパレータ文脈 $`\mathcal{C}^*_T`$ になり、出力・秘密保存核の Giraud–Lurie 双対がそのまま最小サニタイザ列挙になる**。
3. **断絶③【時間・組織・統治の断絶】：「静的形式手法」と「経験的ソフトウェア進化論・AI4SE」の Daedalus による統合**
   「厳密だが時間も組織も投資対効果もない形式手法」と、「時間や負債を扱うが意味の幾何を持たず統計回帰とテスト通過だけに頼る MSR / AI4SE」は 50 年間交わらなかった。SFT を **Daedalus** の内部幾何として統合したことで、仕様変更の順序手戻りと施策撤去後のヒステリシスが印付き二重圏の Lax 障害 $`\sigma_{f,g}`$ になり、技術的負債の追加コストが Fitting 特異点接近から内生的に導かれ、リファクタリング判断が Kempf / Khan–Rydh 導来ブローアップによる不能証拠の最小横断数の減少（損益分岐 $`K^*`$）と余接上界不等式 $`\Delta E + \Delta G \le k`$ になり、AI スウォームの共通盲点と見かけ上の退化修正が独立検証器 $`\mathfrak{M}^*`$ と `.pcc` で統治される。

---

### 4.2 隣接する 7 つの研究分野との比較と 12 軸マトリクス

先行研究への敬意と正確な帰属を前提に、7 つの隣接分野が「どこまで到達し、どこで止まっているか」を整理する。

1. **分野①：形式仕様・ADL・モデル検査（Wright, Alloy, TLA+, Interface Automata, Ivy）**
   プロトコル整合と状態遷移の反例発見を築いたが、最初から完全な仕様を書く必要があり（Law 0 本の試作開発から始められない）、1 本の反例を出して止まるため「凍結箇所を守った全極小変更範囲」「最小追加観測」「段階移行の切り戻し容量」を計算する空間を持たない。
2. **分野②：応用圏論・層意味論（Institutions, Goguen 層意味論, Spivak 代数的 DB, Abramsky 文脈性, Gibson 2026, Young 2026）**
   局所整合の大域貼り合わせ不能性を $`H^0`$ や線形化 Čech $`H^1`$ で捉えた最も近い隣接領域である。ただし既存研究は 1-圏上の集合値前層 $`H^0`$ 検査や、単一言語（Python 等）構文グラフ上の束値・$`\mathbb{F}_2`$ 階数下界にとどまっており、変更範囲凍結下で通常のホモトピー引き戻しが破綻する現象を解決する **Ariadne-$`\infty`$ の印付き Kan 引き戻し**、非可換 Peiffer 2-降下と穿孔 $`k`$-立方体高次干渉 $`\mathfrak{o}_k`$、$`\mathbb{Z}`$ 上のセパレータ導来順像における SNF ねじれと Kempf / 導来 Rees ブローアップによる最小横断数の減少、そして二重圏上の進化幾何（Daedalus）は持たない。
3. **分野③：抽象解釈・段階的型付け・分離論理・E-graph・情報流（Cousot, Gradual Typing, Iris, `egg`/`egglog`, 非干渉性）**
   単一言語内の不動点近似、型注釈 1 軸の漸進化、Iris の分数権限による並行メモリ安全性証明、E-graph 等式飽和、単一経路の非干渉型検査を確立した。これに対し SHIGURE v2 は、① 多言語サービス間で型がどちらも `string` でも意味規約が食い違う障害を扱い、② 分数権限を被覆上の修復複体に組み込んで**所有権再配分の最小変更範囲を逆算**し、③ 個別には秘匿されている複数 API・ログの突合で漏れる**複数出力の集約漏洩を出力・秘密保存核層 $`\mathcal{N}_\ell`$ の $`\check{H}^1`$ として特徴づける**。
4. **分野④：診断・MaxSMT 自動修復・オートマトン学習・ハイブリッド SOS（Reiter, Angelix, MCS, Angluin $`L^*`$, Rutten, Parrilo SOS, KeYmaera X）**
   MaxSAT 自動修復は「有限個のテストを通すこと」を目的関数にするため**テスト過学習（報酬ハッキング）に構造的に弱い**。古典 $`L^*`$ は完全オラクルを前提とし、既存の SOS バリア検証や微分動的論理（KeYmaera X）は実数点空間 $`\mathbb{R}^n`$（実根基）の上で動くため**双対数の無限小変形ジェットを消してしまい**、浮動小数点 SDP 誤差や CAD の二重指数計算量にも直面する（SHIGURE v2 は実根基を取らない構文的 SOS と誤差ゼロの厳密有理 $`LDL^\top`$ 小カーネルで解決する）。
5. **分野⑤：双方向変換・レンズ（Quotient / Symmetric / Edit / Delta Lenses）**
   厳密な `PutPut` 公理の限界を見抜いて商や編集作用へ広げた功績はこの分野にあるが、いずれも固定された 2 表現間に人間が静的な商や補空間を手書きで与える枠組みである。SHIGURE v2 は旧系の全操作語に関して閉じた観測同値関係 $`R_{\mathrm{obs}}`$ を Law から導出し、**最小補償ログ容量**と**有向カット幅制限下の Strangler Fig 切り戻し可能期間**を多段階移行経路の上で計算する。
6. **分野⑥：ソフトウェア進化論・技術的負債・組織論・MSR（Lehman の法則, Conway の法則, DSM, Change Entropy）**
   進化に伴う劣化と組織構造の鏡像性を発見したが、自然言語の経験則・0/1 依存行列（DSM）・過去ログの統計回帰にとどまり、個別 PR への演繹証明や抽象層導入の表示変換設計を持たない。SHIGURE v2 は学習パラメータゼロで仕様曲率 $`\mathcal{F}_\nabla`$、Fitting 退化に伴う追加コスト、ブローアップ損益分岐 $`K^*`$、二複体 Conway 制限核を導出する。
7. **分野⑦：古典 Proof-Carrying Code（Necula PCC）と現代の AI4SE（SWE-bench 等）**
   古典 PCC は単一機械語バイナリの低水準メモリ安全性に閉じており、多言語アーキテクチャの「変更射」を運べない。現代の自律コーディング AI と LLM レビューは、テスト過学習・同系モデルの形式的な相互承認・コンテキスト肥大化と認知負債に無防備である。ArchSig v0.7.0 は `.pcc`（Proof-Carrying Change）、独立な決定論的検証器 $`\mathfrak{M}^*`$、および $`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対でこれを統治する。

#### 12 軸アカデミック比較マトリクス
（**●**：数学的定式化と決定論的計算・証拠生成を完備 ／ **◐**：単一言語・点集合・無記憶・統計相関など強い制限下のみ対応 ／ **—**：対象外）

| 比較軸 | ① 形式仕様・MC (Alloy, TLA+) | ② 応用圏論・層 (Spivak, Young) | ③ 抽象解釈・Gradual・Iris | ④ 診断・APR・$`L^*`$・SOS | ⑤ 双方向変換 (Lenses) | ⑥ 進化・負債・MSR (DSM) | ⑦ 古典 PCC・現代 AI4SE | **SHIGURE v1 (v0.6.0)** | **SHIGURE v2 (v0.7.0)** |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1. 言語横断の意味 Law と雛形合成** | ◐ | ◐ | — | ◐ | ◐ | — | ◐ | **●** | **●** |
| **2. 無限小ジェット保持と退化モック検出** | — | — | — | — | — | — | — | ◐ | **●** |
| **3. 商スタック・線形資産・異種算術統合** | ◐ | ◐ | ◐ | ◐ | — | — | — | ◐ | **●** |
| **4. 段階的な Law 導入と能動 Law 抽出** | — | — | ◐ | ◐ | — | — | — | ◐ | **●** |
| **5. 観測計画と人間 $`\mathcal{Q}^*_F \leftrightarrow`$ AI $`\mathcal{C}^*_T`$ 双対** | — | — | — | ◐ | ◐ | — | — | ◐ | **●** |
| **6. 由来分離・競合解決と集約漏洩検出** | — | ◐ | ◐ | ◐ | — | — | — | ◐ | **●** |
| **7. 凍結相対の極小修復列挙と `<1ms` 消去** | — | ◐ | — | ◐ | — | — | ◐ | ◐ | **●** |
| **8. 並列変更の高次意味干渉（2者〜$`k`$者）** | ◐ | ◐ | — | — | — | — | — | ◐ | **●** |
| **9. 観測同値による可逆移行と切り戻し期間** | ◐ | ◐ | — | — | ◐ | — | — | ◐ | **●** |
| **10. 技術的負債力学・Conway・相関AI統治** | — | — | — | — | — | ◐ | — | — | **●** |
| **11. 変化する仕様の曲率 $`\mathcal{F}_\nabla`$ と解消回数 $`K^*`$** | — | — | — | — | — | ◐ | — | ◐ | **●** |
| **12. 退化修正検知と変更証明書 `.pcc`** | — | — | — | — | — | — | ◐ | ◐ | **●** |

---

### 4.3 純粋数学面での 6 大新規性 ——「既知の HTT や導来代数幾何の当てはめではないか？」への答え

純粋数学者や理論系会議（*Inventiones* / *JACM* / POPL / LICS）の査読者が真っ先に投げる疑問は、**「高次トポス（Lurie HTT）や導来代数幾何（Toën–Vezzosi / SAG）は既知の数学であって、ソフトウェアに名前を当てはめただけではないのか？」** という点である。

答えは明確に **No** である。古典的な高次トポス理論・導来変形論・双有理幾何・シンプレクティック幾何は、理論を閉じるために **4 つの理想化前提**——① 変更範囲の凍結がない無制限の局所可縮性、② 代数閉体または標数 $`0`$ の体（$`1/r!`$ や $`1/2`$ の存在）、③ 連続滑らかまたは groupoid ファイバーの基底移動と双有理不変量のみへの着目、④ 全射・可逆な閉世界の比較写像——を置いてきた。ところがアーキテクチャの修復・観測・進化では、**この 4 前提が具体的な有限反例で破れる**。古典理論へ誠実に帰属させたうえで、その前提破綻点から立ち上がる SHIGURE v2 固有の純粋数学的貢献は、**Ariadne-$`\infty`$・Daedalus・Janus** の $`3 \times 2`$ 構造に対応する次の **6 本の柱** に集約される。

1. **【Ariadne-$`\infty`$ / HTT 側】範囲相対の印付き Kan 引き戻しによる $`\infty`$-降下と、Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則**
   無制限の $`\infty`$-層降下（Joyal–Lurie *HTT* §6.1.2）と交叉加群分類（Whitehead・Brown–Higgins）は古典結果である。しかし変更許可範囲 $`S \subsetneq \mathsf{E}`$ を凍結した途端、引き戻し部分前層が開星近傍の非局所性により制限の右完全性を失い、通常のホモトピー引き戻しは $`* \times^h_{B^r\Pi_r} * \simeq B^{r-1}\Pi_r \neq *`$ という実在しない見かけ上の修復同型類や高次自己同型を生んで破綻する（§2.2 I.1）。SHIGURE v2 は候補閉包 $`\overline{\mathsf{E}} = \mathrm{cl}(\mathsf{E})`$ への制限射が常に **Kan ファイブレーション**になることを示し、**単一の局所強変形レトラクト表現 $`\mathcal{I}_i^\infty`$ から全 $`2^{\lvert\mathsf{E}\rvert}`$ 範囲の修復 $`n`$-groupoid（非可換 Peiffer 2-groupoid を含む）を一括復元する印付き引き戻し定理**を与えた。さらに高次ホモトピー群の交代次元変化（2-ゲージ凍結による $`\Delta\dim\pi_0 < 0`$ の逆転を含む）と**計算論的最小問い合わせ数 $`m_{\mathrm{dec}}(S)`$** を単一等式で結ぶ $`(n+2)`$ 項保存則は、古典ホモトピー論にない新しい定理である。
2. **【Ariadne-$`\infty`$ / DAG 側】$`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 導来余接 4 項保存則・SNF 単因子による最小問い合わせ数の増加 $`+r_{\mathrm{tor}}`$・穿孔 $`k`$-立方体干渉 $`\mathfrak{o}_k`$**
   余接複体と仮想次元自体は Quillen–Illusie・Toën–Vezzosi に、標数 $`p`$ 形式モジュライの分割 Lie 代数は Brantner–Mathew（2019）に帰属する。SHIGURE v2 固有の新規性は 3 点ある。第一に、範囲凍結完全三角から**凍結で生じる特異点での見かけの接自由度 $`+r_S`$ の増加が $`\mathrm{Ext}^1`$ 障害 $`+r_S`$ と最小必要問い合わせ数 $`+r_S`$ で厳密に補償される保存則**を導いたこと。
   第二に、$`\mathbb{Z}`$ 上の自由格子全域で最小単因子素数 $`p \mid d_1`$ での右完全還元 $`-\otimes_{\mathbb{Z}}\mathbb{F}_p`$ により、**最小問い合わせ数が非単元 Smith 標準形単因子の本数 $`r_{\mathrm{tor}}(S,x)`$ だけ $`m_{\mathrm{dec},\mathbb{Z}}^{\mathrm{der}} = m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}`$ へ厳密に増加する定理**（および離散 Arakelov 高さ $`h_{\mathrm{Ar}}`$ の二側評価）を証明したこと。第三に、$`k \ge 4`$ で平方零性が崩れる多重平方零環を穿孔 $`k`$-立方体平方零塔（最高次核 $`I_{\mathrm{top}}^{(k)} = R\varepsilon_1\cdots\varepsilon_k`$）へ分解し、$`1/r!`$ の除算を用いず $`O(k^2 2^k)`$ 部分集合畳み込みで $`\mathbb{Z}, \mathbb{F}_2`$ 上の任意 $`k`$-並列マージ障害 $`\mathfrak{o}_k`$ と最小アダプタを構成した点である。
3. **【Daedalus / HTT 側】印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の Lax 2-関手構成・離散有理曲率閉形式・観測同値関係による局所化**
   滑らかな多様体上の水平分布曲率は O'Neill（1966）に、局所共デカルト・ファイブレーションの一般論は Lurie（*HTT* §2.4.2）に帰属する。しかし groupoid ファイバーのままでは離散 $`\mathbb{Z}`$ ファイバー上で曲率が恒等的にゼロへ消滅し、O'Neill 理論は特異点も離散コミットも非可逆移行も扱えない。SHIGURE v2 は非ゲージファイバー内変位を非可逆垂直セルに持つ**印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の Lax 構成**を与え、単一の 2-単体 Lax 障害 $`\sigma_{f,g}`$ が「離散ブランチ順序曲率 $`\mathcal{F}_\nabla`$（厳密有理閉形式と連続極限での O'Neill 一致）」「施策 100% 撤去後の残留ヒステリシスと 0 次 Fitting 退化軌跡への到達」「操作語に関する観測同値局所化 $`\mathbb{D}[W_{\mathrm{obs}}^{-1}]`$ 上の `PutPut` 公理を仮定しない切り戻し容量」を統一することを示した。あわせて $`\mathbb{Z}`$ 上の**有効セパレータの一意確定（0-切断・相対接空間零・単一連結成分）＋単模 SNF $`\iff`$ 計量普遍な無調整合流**の必要十分同値を確立する。
4. **【Daedalus / DAG 側】$`\mathbb{Z}`$ 上の Khan–Rydh / Kempf 導来ブローアップによる最小横断数の減少（$`K^*`$）と余接推移完全三角（$`\Delta E + \Delta G \le k`$）**
   拡張 Rees 代数による導来ブローアップの基底変換可換性は Khan–Rydh（2018）に、行列式多様体の Grassmann ベクトル束解消は Kempf（1973）に帰属する（古典ブローアップは §2.2 II.2 の $`\mathbb{Z}[x,y]/(2x-y^2)`$ で基底変換時の次元不一致を起こす）。SHIGURE v2 固有の発見は、**片側最大階数の中間対象 $`I`$ の導入が $`\mathbb{Z}`$ 上の Kempf ベクトル束解消 $`\mathrm{Tot}(\mathcal{S}_r^{\oplus p}\to\mathrm{Gr}(r,q)_{\mathbb{Z}})`$ として構造層の導来順像を保存（$`\mathbf{R}\pi_*\mathcal{O}\simeq\mathcal{O}`$）しながら、表示依存量である不能証拠の支持ハイパーグラフの最小横断数を $`p \to 1`$ へ減少させて予算上限内での修復可能性を回復させる定理**（および閉形式の損益分岐回数 $`K^*`$）にある。さらに前商仮想次元増分 $`k > 0`$ の準正則拡張に対する余接推移完全三角から、**上界不等式 $`\Delta E + \Delta G \le k`$**（射影分解 $`\Delta E=0, \Delta G=k`$ と障害解消 $`\Delta E>0`$ の分離）を導出する。
5. **【Janus / HTT 側】開閉 Recollement 双対・セパレータ導来順像 $`H^2`$-ねじれとしての SNF 合同保持・出力・秘密保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 完全列**
   開・閉 Recollement 自体は Artin–Grothendieck–Verdier・Lurie（*HA* §A.8）に、非可換 $`H^1`$ 完全列は Giraud（1971）に帰属する。SHIGURE v2 は観測・未観測の開閉 Recollement の Fracture 正方形から開世界の三値判定単調性（未観測閉因子可縮＝`complete` の必要十分性）を導き、Alexandrov 空間 Recollement 上で **人間の Leray 焦点平面商 $`\mathcal{Q}^*_F = \mathbf{R}p_{F*}\mathcal{F}`$ と並列 AI の極小セパレータ導来順像文脈 $`\mathcal{C}^*_T = i_T^*\mathbf{R}j_{\mathrm{ext},*}\mathcal{K}_{\mathrm{ext}}`$ を双対構成して、古典 Zariski 消去が落とす SNF 剰余合同が $`H^2(\mathcal{C}^*_T)_{\mathrm{tors}}`$ の $`\mathrm{Ext}^1_{\mathbb{Z}}`$ ねじれに一致する**ことを証明する。
   同時に、出力保存層単体の $`\check{H}^1(\mathcal{K}_\ell)=0`$ が見逃す複数出力の突合漏洩を、出力・秘密保存核 $`\mathscr{N}_\ell = \mathrm{hofib}(\mathscr{K}_\ell\twoheadrightarrow\mathscr{H}_\ell^{\mathrm{loc}})`$ の Giraud–Lurie 接続写像 $`\partial_{\mathrm{leak}}`$（および標数 $`2`$ の有限エタール秘密分散・等濃度 torsor による相互情報量 `0.000` bit の原因特定）として特徴づける。
6. **【Janus / DAG 側 & 半代数層】PTVV $`(-1)`$-シフト臨界軌跡の除算を含まない二次形式 $`Q_\omega`$・余分な退化成分を捕捉する導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$-監査・冪零保持の構文的有理 SOS**
   導来臨界軌跡の $`(-1)`$-シフト・シンプレクティック構造は PTVV（2013）に、トラス応力安定性は Calladine–Connelly に帰属する。しかし標数 $`2`$ では PTVV 接複体の Hessian ブロック $`\mathbf{H}_\omega`$ が対角二乗項で $`2\equiv 0`$ へ消滅し、ゼロ乗算モック $`A=k[t,z]/(tz)`$ の余分な退化成分 $`y=(0,1)`$ では局所環上で $`\Omega^1_{A/B}`$ が自由になって古典 $`\mathrm{Tor}_1^A(\Omega^1_{A/B},\kappa(y)) = 0`$ が退化を見逃す。
   SHIGURE v2 は $`\mathbf{H}_\omega`$ の**二次精錬である除算を含まない Hasse–Schmidt 形式 $`Q_\omega(u) = \langle\omega, F^{(2)}(u)\rangle`$** と $`s`$ 次 Fitting 条件による全標数 4 類型分類（多層防御 vs 定数アサーションによる可解要求空間の退化）、余分な退化成分と $`I_{\mathrm{deg}}^2`$ 退化を無条件に捕捉する**導来余接ファイバー等式 $`\Delta s_{\mathrm{deg}}(y) = \dim H^{-1}(\mathbf{L}\iota_y^*\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}) - s_{\mathrm{gen}}`$**、および双対数ジェットを保つ**構文的有理 $`LDL^\top`$ SOS と対数モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上の座標閉部分スキーム・最小初期資源数 $`k^*`$ の理論**を確立する。

---

### 4.4 工学面での 5 大パラダイム転換

1. **「1 候補の点検査（Pass / Fail）」から「Why の計算体系と問い横断再利用」へ**：
   SHIGURE 論文が Geth 実証で示した「答えの直接流用は 1 / 3,870 件だが、幾何学的構造を保存すれば 8 個の不能証拠→64 変更範囲・496 要求方向を再求解ゼロで再現でき、三進テスト設計で 544 / 544 出力一致と 7.56 倍高速化が得られる」という原理を、設計・テスト・並列マージ・段階移行・進化予測の全工程へ広げる。
2. **形式手法 50 年の壁「初期モデリングの負担と All-or-Nothing 断絶」の突破（Day 1 → Year 10）**：
   Law 0 本（$`\bot_{\mathrm{vibe}}`$）から基幹厳密保証（$`\top_{\mathrm{mc}}`$）までが同じモノレポ内で同居できる段階的な Law 導入、言語パーサ非内蔵の計算核と `plan-obs` による `< 1%` 焦点誘導で LLM 意味読解・既存静的解析・実行観測を束ねる 4 層ハイブリッド観測、ハルシネーションゼロの 3 ビュー逆翻訳により、週末プロトタイプから 1,000 万行の基幹系までツールを乗り換えずに成長できる。
3. **経験的な比喩・相関メトリクスから「外生パラメータゼロの第一原理計算力学」へ**：
   循環的複雑度や変更行数回帰のような事後指標ではなく、仕様曲率 $`\mathcal{F}_\nabla`$、Fitting 退化に伴う追加コスト、ブローアップ損益分岐 $`K^*`$、二複体 Conway 核、観測同値関係 $`R_{\mathrm{obs}}`$ に基づく切り戻し容量によって、「いつ・どこに中間インターフェースを導入すべきか」「チーム編成とモジュール分割のどちらを見直すべきか」を事前計算する。
4. **局所消去逆転の克服（`< 1 ms` 増分ゲート）と Proof-Carrying Change（`.pcc`）による CI・監査刷新**：
   SHIGURE 論文 7.5節で見つかった 64 部分局所消去の 4.8 倍逆転を静的 Nice 木 Schur 補元で `< 1 ms` の消去ゼロ更新へ転換し、さらに小カーネルが数ミリ秒で検算する `.pcc` 証明書によって「3 ヶ月の全量回帰テストと自然言語の監査書類」を「未変更 95% 領域への影響ゼロ機械証明」へ置き換える。
5. **LLM を巨大化しても原理的に消えない「AI 駆動開発の 3 大リスク」の決定論的統治**：
   ① 報酬ハッキング・テスト過学習、② 同系 AI どうしの形式的な相互承認（共通盲点）、③ 人間の認知負債とエージェントのコンテキスト肥大化、という 3 大リスクに対する数学的ガバナンス基盤を与える。

---

### 4.5 トップ国際会議・論文誌の 6 論文ポートフォリオと「Reviewer #2」突破戦略

代数幾何やコホモロジーをシステム系トップ会議（POPL, CAV, ICSE, IEEE S&P, FSE）へ出すとき、査読者が抱く一番の不安は「査読期間内に数学のエッジケースまで正しいか確信を持てないこと」である。そこで [論文作成ガイドライン](../paper/guideline.md) の方針通り、**① arXiv / Zenodo プレプリントでは紙上証明と Lean 検証範囲を明記して迅速に公開し、② 査読付き国際会議・論文誌へ投稿する論文は、主張する数学定理を `Formal/SHIGURE/` 本線で 100% Lean 4 機械検証してから出す** という二段階の公開方針を強みにする。

また「全部入りの巨大論文」を 1 本出して孤立するのを避けるため、基礎モノグラフ `M0` を共通の引用基盤としつつ、各コミュニティ固有の未解決問題から入る **5 本のフラッグシップ論文（`P1〜P5`）** に切り出して展開する。

| 論文 ID | ターゲット会議・誌 | 最初の 2 ページで査読者を掴む問い（Hook） | 切り出す中核貢献と対照実験 |
| --- | --- | --- | --- |
| **M0** | **arXiv 先行公開** → **JACM / MSCS / LICS** | **「70 年間の Tarski 的点集合意味論を越える高次トポス × 算術導来幾何」**：なぜ検証・範囲付き修復・最小観測・仕様抽出・段階移行・進化投資対効果が Ariadne-$`\infty`$・Daedalus・Janus の単一の計算体系で閉じるのか。 | SHIGURE v2 全体の包括純粋数学モノグラフ（印付き Kan 引き戻し、Postnikov／導来余接・SNF 問い合わせ保存則、二重圏 Lax 曲率、Kempf 解消による最小横断数の減少、開閉 Recollement とシフト臨界精錬；後続 P1〜P5 の共通引用基盤）。 |
| **P1** | **POPL** または **OOPSLA** | **「開閉 Recollement による段階的な Law 導入（Gradual Lawfulness）と、テスト全通過 AI パッチの導来退化修正監査・`PutPut` なき段階移行の切り戻し可能期間」** | Recollement 4 軸精度空間の単調保証、導来余接ファイバー次元差 $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$ と $`(\mathcal{K}^{\ker}_\tau, \mathcal{C}^{\mathrm{cok}}_\tau)`$ 消滅 3 分類、$`\mathbb{D}[W_{\mathrm{obs}}^{-1}]`$ 可逆移行、穿孔 $`k`$-立方体干渉 $`\mathfrak{o}_k`$ の Lean 証明＋意味論評価。 |
| **P2** | **CAV** または **PLDI / TACAS** | **「局所消去の 4.8 倍逆転を `< 1 ms` に変える印付き Nice 木 Schur 補元と、冪零ジェットを保つ厳密有理 $`LDL^\top`$ SOS・対数モノイドサイフォン・`.pcc` 小カーネル」** | 印付き Nice 木 Schur 消去の大域解一致定理、実根基非縮約の有理 SOS と 2 段単位イデアル $`\mathrm{AG}\,\mathrm{EF}`$・サイフォン 3 階層定理、`.pcc` 小カーネル健全性＋**Z3 (MARCO) / cvc5 / Alloy 6 / Soufflé との直接速度比較**。 |
| **P3** | **ICSE** または **FSE** | **「なぜ万能なアーキテクチャ俯瞰図は存在しないのか —— 人間の Leray 焦点平面商 $`\mathcal{Q}^*_F`$ と並列 AI セパレータ導来順像文脈 $`\mathcal{C}^*_T`$ の双対と、`Idem(W^-1 C)` 読解統合」** | 一様粗視化の不可能性、Alexandrov Recollement による $`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$（SNF $`H^2`$-ねじれ保持）双対と無調整合流同値定理、$`k`$-点閉の能動抽出＋**10万〜100万行級 多言語 OSS ＆ 20 並列 AI スウォーム対照実験**。 |
| **P4** | **IEEE S&P** または **ACM CCS** | **「個別マスク済み出力の突合漏洩（Safe Alone, Leaky Together）を捕捉する Giraud–Lurie 情報流完全列と、同系 AI の共通盲点を破るゼロトラスト `.pcc` 監査」** | 出力・秘密保存核 $`\mathscr{N}_\ell = \mathrm{hofib}(\pi_H)`$ の接続写像 $`\partial_{\mathrm{leak}}`$ と等濃度 torsor による相互情報量 `0.000`-bit 原因特定定理、相関モデル下の独立検証器 $`\mathfrak{M}^*`$＋機密推論遮断・未起動の潜在依存を含む分割 PR の阻止実証。 |
| **P5** | **FSE** → **TOSEM / IEEE TSE** | **「比喩に頼る技術的負債論からの脱却 —— 学習パラメータ 0 個でリファクタリング損益分岐 $`K^*`$・過剰抽象 $`\Delta E+\Delta G\le k`$・仕様順序手戻りを予見する Daedalus 進化力学」** | 二重圏離散曲率閉形式 $`\mathcal{F}_\nabla(\square_{a,b})`$, シフト臨界 4 類型と $`L`$ 世代混在の障害次元公式、Kempf 導来ブローアップの損益分岐 $`K^*`$、余接上界三角と Conway 核の Lean 証明＋**10〜20 個の長寿命 OSS での時間軸前方予測実験**。 |

#### 懐疑的な「Reviewer #2」からの 5 大想定批判と正面突破策

| Reviewer #2 の定番批判 | 理論と対照実験による正面からの回答 |
| --- | --- |
| **①「代数幾何は大げさ（Overkill）だ。Z3 (SMT) や Alloy (SAT)、Soufflé (Datalog) で十分では？」** | 単一固定線形制約の極小修正集合（MCS）と一致する範囲を自ら同値命題として明示した上で、フラットな論理節に潰すと消える 4 つの構造（商スタックの同型非爆発、$`\mathbb{Z}`$ ねじれと $`k`$-並列干渉 $`\mathfrak{o}_k`$、8 個の不能証拠→64 範囲の再求解ゼロ再利用、`< 1 ms` Nice 木更新と数ミリ秒検算 `.pcc`）を分離する。連続開発クエリで **Z3 / cvc5 / Alloy 6 / Soufflé と直接ベンチマーク比較**し、再列挙数秒〜タイムアウト対 `< 1 ms` の差を示す。 |
| **②「結局 `.atoms / .law / .archmap` を書く初期モデリングの負担が高いのでは？（Saleor の過去記録でも手作業より遅かったのでは？）」** | [n1018](n1018_archsig_practical_validation_retrospective.md) の Saleor 初期記録（通常 28.3 分 vs 旧版手動全量観測 44.0 分）と [n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md) の v0.6.0 立ち上げ実測（Medusa 初期 14 コマンド・RQ TLA+ フラット化 `1.77 倍` 重複）を**正直な Before ベースラインとして正面から引用**し、① 段階的な Law 導入（Day 1 は Law 0 本）、② LLM 意味読解に対する `plan-obs` 焦点誘導（RQ 実測で `12,364` 行中 **`52` 行＝`0.42%`** の読解で完結）と SKILL 経由の外部静的解析ハブ取り込み、③ `lock --relocate`（Axum 6 コミットで行ずれ **`22/22 = 100%` 無編集修復**）と多エンティティ直接 TLA+ 出力で初期・継続コストがどう下がるかを実測比較する。特に **連続 10 PR 縦断実験**で PR #2〜#3 以降の累積工数逆転を示す。 |
| **③「Geth のようなきれいな残高加算だけでなく、複雑な 100 万行の業務 OSS（ORM・認可・非同期・例外）で動くのか？」** | すでにリリース版 v0.6.0 の横断実測（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)）において、算術ゼロの認可・マルチテナント（OpenFGA: `20〜30 ms`）、Python 非同期ジョブ・`fork` リース異常（RQ: 二重実行と孤児ジョブの 2 欠陥検出）、EC 割引・丸め・非可換順序（Medusa）、Rust Web フレームワーク実コミット列（Axum `HEAD` の PR `#3926` 非対称バグ検出）、Edge ミドルウェア（Hono）、分散合意（HashiCorp Raft: `1,152` Atom 検証 `43.8 ms`）の **4 言語 6 大 OSS で実欠陥検出と数十 ms 応答を実証済み**であり、v0.7.0 では有限到達可能性 `reachable<E>` と前段スライス＋Nice 木で 100 万行超・`< 1 ms` 増分応答へ引き上げる。 |
| **④「LLM 読解に依存していて大丈夫なのか？ `.archmap` を誤読したら GIGO（ゴミを入れたらゴミが出る）ではないか？」** | **まず比較対象のベースラインを現実の開発現場に揃える**。この批判は「ArchSig を使わなければ、人間が決定論的な解析だけでコードを書いている」という架空の世界を比較対象にしているが、**実際にはいま多くの人がすでに LLM のコード読解にもとづいてそのままプログラムを書き、マージしている**。通常の LLM 開発では「LLM の読解 → コード生成」がブラックボックスのまま直結し、誤読や見落としが検証されずにコードへ紛れ込む。ArchSig は決定論の世界に LLM の不確実性を持ち込むのではなく、**すでに LLM 読解で動いている現代の開発から読解結果を `ArchMap` として外に取り出し、決定論的な検証・矛盾検出・監査可能性を持ち込む基盤**である。その上で技術的にも ① 判定結果の直接書き込みに対する文法拒否と `archsig.lock`（`*.law` ダイジェスト固定を含む）鮮度検査、② 取得手段の厳格分離と `static_analysis` / `runtime_observation` 確定事実への `llm_candidate` からの上書き禁止、③ 複数情報源の競合保持と `triage` MUS 特定＋呼び出し区間上の Karoubi / E-graph 粒度正規化（OpenFGA 実測で確認された LLM 間矛盾と 1 対 2 分割揺れの解消）、④ 未確定候補や網羅宣言（`complete`）欠落に対する未決（`undetermined`）判定、⑤ 独立な決定論的検証器 $`\mathfrak{M}^*`$・退化修正監査 `diff --audit-patch`・実コード再観測の **5 重の防衛線**を示す。実験でも「素の LLM 直結生成」を対照ベースラインに置きつつ `.archmap` に 5%〜30% の敵対的誤読・退化パッチを注入し、偽合格 **0 件** を実証する。 |
| **⑤「曲率 $`\mathcal{F}_\nabla`$ や損益分岐 $`K^*`$ は物理・幾何用語を借りたパラメータ合わせ（Curve-Fitting）ではないか？」** | 統計回帰の学習パラメータは **0 個** であり、すべて Law と構造行列から決定論的に導かれる代数交換子とコスト比である。実験では長寿命 OSS の履歴を時刻 $`T_0`$ で過去と未来に厳格分割し、**学習パラメータ 0 個の $`\mathcal{F}_\nabla, K^*, R_{\mathrm{obs}}`$** と、過去データでの学習を許した従来 MSR / 機械学習指標（循環的複雑度・Change Entropy・DSM・勾配ブースティング）で未来のリバート・波及増大を前方予測で比較検証する。 |

---

## 5. 数学本文の拡張イメージと今後の進め方

### 5.1 SHIGURE v2 数学本文の章立てイメージ（全 12 部 38 章案）

現行の [AAT / SHIGURE 数学本文（第I〜VII部：第1〜24章・付録A–E）](../aat/algebraic_geometric_theory/README.md)はそのまま土台として保ち、その上に第VIII〜XII部（第25〜38章）を積み上げるイメージを置いておく（数学本文自体はこれまで通りツール名や LLM などの工学語彙を入れない純粋数学として書き、開発現場や ArchSig CLI・実証仮説との対応辞書は外側のインターフェース文書に置く）。

| 部 | 章構成イメージ | 主なテーマ |
| --- | --- | --- |
| **第I〜VII部** | 第1〜24章 ＋ 付録A〜E | **現行 SHIGURE v1 数学本文**（変更せず土台として保持） |
| **第VIII部** | 第25〜27章 | **Ariadne-$`\infty`$：範囲相対 $`\infty`$-降下・算術導来修復・非可換表現**（候補閉包上の印付き Kan 引き戻し・非可換 Peiffer 2-アリアドネ・Postnikov $`(n+2)`$ 項保存則、$`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 導来余接 4 項保存則・SNF 単因子による問い合わせ数増加 $`+r_{\mathrm{tor}}`$・穿孔 $`k`$-立方体干渉 $`\mathfrak{o}_k`$ と $`C_2`$-ホモトピー不動点、非可換表現スタック・King 安定性・半環／トロピカル Fliess–Hankel と $`m=n`$ 相転移） |
| **第IX部** | 第28〜30章 | **資源・エフェクト・対数モノイド半代数ガード・開放系**（分数権限余代数・線形資産群・Saga ホロノミー・Foata 交換子、冪零保持の構文的有理 $`LDL^\top`$ SOS・2 段単位イデアル $`\mathrm{AG}\,\mathrm{EF}`$・対数モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上の座標閉部分スキームと最小初期資源数 $`k^*`$、Quantale 豊穣 Lax 二重スタックと Weil 制限による最弱環境仮定 $`\mathcal{A}_{\min}`$） |
| **第X部** | 第31〜34章 | **Janus：開閉 Recollement 双対・情報流・シフト臨界構造・算術トロピカル縮約**（開閉 Recollement と 4 軸開世界精度空間 $`(\mathbb{G}, \sqsubseteq)`$・$`\mathrm{Idem}(W^{-1}\mathcal{C})`$ 正規化・$`k`$-点閉の能動抽出、出力・秘密保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 情報流完全列と有限エタール秘密分散、PTVV $`(-1)`$-シフト臨界軌跡の Hasse–Schmidt 二次形式 $`Q_\omega`$ 4 類型と退化成分の導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$、トロピカル扇・印付き Nice 木 Schur 補元・離散 Arakelov 高さ二側評価） |
| **第XI部** | 第35〜37章 | **Daedalus（SFT 統合核①）：$`(\infty,2)`$-Lax 仕様進化・導来ブローアップ・可逆移行**（印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の Lax 2-関手・離散曲率閉形式 $`\mathcal{F}_\nabla`$・撤去後ヒステリシス $`\mathcal{H}_{f,r}`$ と刻み付き経路スタック降下、Fitting 退化に伴う 3 大追加コスト・単模分離部分表示の費用不変性・導来ファイバー積の障害次元公式・Khan–Rydh / Kempf 導来ブローアップによる最小横断数の減少と $`K^*`$・余接上界三角 $`\Delta E+\Delta G\le k`$、観測同値局所化 $`\mathbb{D}[W_{\mathrm{obs}}^{-1}]`$ と最小補償ログ容量） |
| **第XII部** | 第38章（＋証明書体系） | **SFT 統合核②：組織・スウォーム統治双対と変更証明書理論**（二複体 Conway 制限核・独立な決定論的検証器 $`\mathfrak{M}^*`$ と等濃度 torsor による統計的独立な原因特定、Alexandrov Recollement による Leray 焦点平面商 $`\mathcal{Q}^*_F \leftrightarrow`$ セパレータ導来順像 $`\mathcal{C}^*_T`$［SNF $`H^2`$-ねじれ保持］双対、2 段短完全列による消滅 3 分類、5 段依存 GAT $`\mathbb{G}_{\mathrm{PCC}}`$ と多視点商射影） |

### 5.2 実測と自己解剖で定まった初手（`Core 0` の 6-PR 無退行計画）と、柔軟に残しておく論点

「1. SFT の完全統合」「2. FieldSig を廃止し ArchSig に一本化」という 2 つの大方針に加え、6 大 OSS 実測（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)）・異分野逆輸入実験（[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)）・そして **`ArchSig v0.6.0` 自身による `tools/archsig`（26.7 万行 Rust）の自己解剖（[n1026 §3](n1026_archsig_v0_6_0_technical_debt_first_principles.md)）** によって、**ArchSig v0.7.0 の最初のマイルストーン（`Core 0 → Core 1/2`）の投資対効果と厳密な PR 順序** まで確定した。

自己解剖が明らかにしたとおり、現行 v0.6.0 の $`7 \times 10`$ 個別変換構造（49 配線＋21 箇所の未接続ギャップ）を先に **`Core 0`（`UnifiedSoundnessGate`＋`CoiPatchSparseIr` ハブ、初期導入費用 28 モジュール辺）** へブローアップしておくと、v0.7.0 の主要 8 機能のうち **5 機能目（厳密有理値 $`K^*_{\mathrm{rat}} = 112/23 \approx 4.87 \implies K^* = 5`$）で導入コストを完全回収** し、8 機能完了時点で結合辺を `27.7%` 削減しつつ既知負債 7 件＋自己解剖で新発見した内部バグ 6 件（`NEW-1..NEW-6`）を一掃できる。`compose --migrate` が導出した最小一時ブリッジ滞在（合計 13 bridge-PR）の **6-PR 無退行ロールアウト順序** は次の通りである：

1. **PR 1 (`sub_lock_store`)**：`archsig.lock` への `*.law` ダイジェスト束縛・スナップショット到達可能 `origin` 限定・影響範囲（Cone-of-Influence: COI）局所ハンドル＆作用射デルタ overlay。
2. **PR 2 (`sub_sparse_ir`)**：全コマンド前段の COI スライスとパッチ局所疎 IR ハブ `CoiPatchSparseIr`（$`7 \times 10 \to 7 + 10`$ 正規化、異種環混在汚染の根絶）。
3. **PR 3 (`sub_search_tla`)**：`solve --optimize` の単項表現係数上限 `<= 16` 撤廃・`plan-obs` の列挙 `Data` 型＆COI スライス対応。
4. **PR 4 (`sub_soundness_gate`)**：共通健全性ゲート `UnifiedSoundnessGate` 新設（複数引数 `Owned<E, s>` の部分評価束縛修正を含む）。
5. **PR 5 (`sub_compose_flow`)**：`assemble` の親子・矢印・`completes` 保持と連結検査、3+ `merge` の overlay 出力と多重平方零の具体点再評価、`migrate` の `phase`/`step` 統合と `after` 順序イデアル上の有向カット幅 DP＋切り戻し検査。
6. **PR 6 (`sub_decision_cmds`)**：`verify` / `diff` / `triage` の全判定コマンドを共通ゲートへ接続（開世界 `complete` 網羅性と `when` 該当組 0 件の自明化監査の完全統一）。

この 6 PR で `Core 0` の盤石な土台を敷いた直上に、`< 1 ms` 平衡 Nice 木 Schur 補元、`verify --all-words` 内の有理 Farkas/SOS・2 段 `--reach-forever`、サイフォン枯渇防止（`verify --siphons` / `solve --siphon-safe`）、多エンティティ直接 TLA+ 出力、および LLM 読解の粒度揺れを吸収する Karoubi / E-graph 正規化を積み上げていく。

一方で、次のような細部の UX・運用設計は最初からガチガチに縛らず、プロトタイピングと実コード実験を回しながら柔軟に決めていく。

- バイブコーディング向けの「数学ゼロ UX」（エディタ拡張・MCP / AI エージェント SKILL・Web UI カード）の具体的な見せ方と、標準プリセット雛形ライブラリの最初のラインナップ。
- `.pcc` 証明書の具体的なシリアライズ形式（バイナリ／JSON 表現）および分割 `maps/*.archmap` の Git / CI パイプラインへの一番気持ちよい組み込み方。
- 既存の `docs/sft/` 文書群をどのタイミングでどの粒度で再編・アーカイブするか。

---

## 参照

### 公開済み論文・リリース
- **SHIGURE 論文**：Hiroyuki Nakahata, *SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry*, [arXiv:2612.22869](https://arxiv.org/abs/2612.22869), December 2026（再現資産 Zenodo DOI: [10.5281/zenodo.25205222](https://doi.org/10.5281/zenodo.25205222)、リポジトリ原稿: [outreach/paper/shigure](../../outreach/paper/shigure/README.md)）
- **Rising Sea 論文**：Hiroyuki Nakahata, *Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction*, [arXiv:2609.27638](https://arxiv.org/abs/2609.27638), September 2026（Zenodo DOI: [10.5281/zenodo.22913488](https://doi.org/10.5281/zenodo.22913488)、リポジトリ原稿: [outreach/paper/rising-sea](../../outreach/paper/rising-sea/README.md)）
- **SAGA 論文**：Hiroyuki Nakahata, *SAGA: A Comparison Theorem for Local-to-Global Software Architecture*, [arXiv:2608.21458](https://arxiv.org/abs/2608.21458), August 2026（Zenodo DOI: [10.5281/zenodo.21603761](https://doi.org/10.5281/zenodo.21603761)、リポジトリ原稿: [outreach/paper/saga](../../outreach/paper/saga/README.md)）
- **ArchSig v0.6.0**：[GitHub Release v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0)

### リポジトリ内の関連文書・先行ノート
- [研究の全体目標](../research_goal.md)
- [代数幾何的 AAT / SHIGURE 数学本文（第I〜VII部：第1〜24章・付録A–E）](../aat/algebraic_geometric_theory/README.md)
- [ソフトウェアの場の理論（SFT）](../sft/software_field_theory.md) / [AAT とのインターフェース](../sft/aat_interface.md)
- [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md) / [ArchSig 公開用語集](../tool/archsig_terminology.md)
- [n1018: 実在 OSS での ArchSig 実践検証の振り返り](n1018_archsig_practical_validation_retrospective.md)
- [n1019: SHIGURE 表現可能性設計](n1019_shigure_representability_design.md) / [n1020: SHIGURE 多項式特殊化](n1020_shigure_polynomial_specializations.md)
- [n1021: 統合ツールスイート構想 — ソフトウェア工学の Rising Sea](n1021_unified_tool_suite_rising_sea.md)
- [n1022: ArchSig v0.6.0 の強みと論文に向けた研究課題の棚卸し](n1022_archsig_v0_6_0_research_inventory.md)
- [n1024: リリース版 ArchSig v0.6.0 による 6 大 OSS 横断実測と SHIGURE v2 / ArchSig v0.7.0 への洞察](n1024_archsig_v0_6_0_oss_empirical_insights.md)
- [n1025: リリース版 ArchSig v0.6.0 による 6 領域の異分野自由実験とソフトウェア工学への逆輸入](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)
- [n1026: リリース版 ArchSig v0.6.0 による「技術的負債」の第一原理実測と `tools/archsig` 自己解剖](n1026_archsig_v0_6_0_technical_debt_first_principles.md)
- [n1027: SHIGURE v2 の純粋数学基礎 — 高次トポスと算術導来代数幾何による修復・進化・開閉双対](n1027_shigure_v2_mathematical_foundations.md)
