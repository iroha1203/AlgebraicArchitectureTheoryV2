# G-146-aat-degenerate-separation-and-finite-word-bounds — 見かけの適合の分離と多項式・ガード付き変更列の有限決定

- `id`: `G-146-aat-degenerate-separation-and-finite-word-bounds`
- `status`: `completed`
- `research mode`: `conjecture-discovery`
- 実行スキル: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md)
- 親プログラム: [n1040（AAT・SHIGUREが解くべき10の問題）](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 3 問（見かけの適合の分離と変更列の有限決定）
- tracking Issue: [#8595](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8595)（`Discovery Loop: G-146-aat-degenerate-separation-and-finite-word-bounds`）
- 成果物: `research/reports/G-146-aat-degenerate-separation-and-finite-word-bounds.md`

## 1. 研究目的と中心の問い

> **具体的な値の上での全実行テストを通過する系であっても、退化実装・例外握り潰し・未起動の休眠配線と、意図された健全な多層防御とは、冪零試験点や導来余接の上で本質的に分離する。さらに全域多項式操作やガード付き変更列では、幾何点での安定手数と冪零試験点・一般可換環上での安定手数、ならびに永久安全性と退路維持（$\mathrm{AG}\,\mathrm{EF}$）の決定可能性が大きく乖離する。見かけの適合と健全な冗長構造を分離する最小の試験代数、任意長の変更列に対する一様有限決定語長の上下界、およびガード付き・準アフィン生存領域における永久安全性判定の臨界条件を、共通の数学的構造から決定できるか。**

[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) が変更先行試験による延長性と試験幅を、[G-144](G-144-aat-change-containment-and-structural-decoupling.md) が変更波及の封じ込めと並列統合容量・中間抽象を、[G-145](G-145-aat-lifting-comparisons-and-migration-gluing.md) が抽象化に沿う比較の持ち上げと移行経路貼り合わせを扱うのに対し、本 GOAL では**非被約・冪零試験点による退化実現の分離**と**多項式・ガード付き変更列の有限決定および永久退路維持**を対象とし、特殊例に制限しない一般の **大定理の予想** を発見・確定することを目的とする。

**解法に用いる数学的枠組みは事前に固定しない。** 導来余接 $H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})$、Hasse–Schmidt 二次精錬 $Q_\omega$、高次 Kuranishi 障害、普遍環 $\mathbb{Z}[a, b, x]$ のイデアル安定化と素数冪ねじれ、冪零ジェット保存の SOS 証明書はいずれも有力な候補であるが、検証と反証の過程で複数領域を統一的に説明できる別の不変量や構造が得られれば、それを採用してよい。

## 2. 出発点となる 3 つの設定と既知の乖離例

次の 3 つの異なる設定において、具体値（被約点）や古典的判定では一致・通過するにもかかわらず、冪零試験点・正標数や素数冪ねじれ・任意長の変更列において本質的な乖離が生じる具体例を出発点とする。

### 設定 A：具体点での適合検査を通過する退化実現・休眠配線と、健全な多層防御の分離（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §§4.4–4.5・[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.1・[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §§5.1–5.2）

- **局所観測と大域挙動の乖離 1（具体点・古典 Kähler 微分・1 変数ジェットでの未検出）**: 単一 Law $tz = 0$ の退化成分 $V(t)$ 上の点 $y = (0, 1)$ ではヤコビ階数が低下している（$\Delta s_{\mathrm{deg}}(y) = 1$）にもかかわらず、局所環での自由化により古典 Kähler 微分ではすべての $i \ge 1$ で $\mathrm{Tor}_i^A(\Omega^1_{A/B}, \kappa(y)) = 0$ となる（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §4.5 命題 4.5）。また 2 分割 PR に分割導入された未起動の 3 段シフト配線は具体点での全無限語実行を通過する一方、二重数環 $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$ 上の検査では伝播ホップ数 $m_0 = 3$ で即座に違反を検出する（[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.1 定理 1.3）。さらに標数 0 のせん断系 $f(x, y) = (x + y, y),\ \rho = x^s$（$s \ge 2$）では、任意次数の 1 変数切断環 $k[t]/(t^{r+1})$ をすべて試しても 1 手で止まり、独立 2 方向かつ次数 $s$ 以上の冪零試験（$s = 2$ では $k[u, v]/(u^2, v^2)$）なしに真の遅延 $B_{\mathrm{sch}} = s$ を検出できない（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §§5.1–5.2 式 `(6)`・反例 J）。
- **局所観測と大域挙動の乖離 2（健全な多層防御との層別と正標数）**: 標数 2 の冗長制約系 $F(t; z_1, z_2) = (z_1 - t, z_1 - t + z_2^2)^\top$ では古典 PTVV Hessian が恒等的に零になるのに対し、除算不要の Hasse–Schmidt 二次精錬 $Q_\omega$ が $\nu = 2$ 障害を検出し健全な多層防御（類型 (I)）を保証する（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §4.4 定理 4.4・反例 4.4c）。また導来余接ファイバー $H^{-1}(\mathbf{L}\iota_y^*\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}})$ は退化階数低下を無条件に捉え、非全射層射の 2 段短完全列は本来の修復・例外握り潰し・外側隠蔽を 3 分類する（同 §4.5 定理 4.6）。
- **未解決課題**: $Q_\omega|_{\ker J_z}$ の部分退化、$Q_\omega|_{\ker J_z} \equiv 0$ かつ高次ファイバー障害 $\nu \ge 3$（Kuranishi 障害）が残る領域、および横断スライス上の $\nu \ge 2$ 要求障害を含む中間領域の完全層別化（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §4.4 定理 4.4(3) 末尾）、ならびに具体点全語実行を通過する休眠配線・退化実装を任意標数・任意可換環上で健全な冗長構造から分離するための最小冪零試験族（ジェット次数と独立方向数）の特徴づけ。

### 設定 B：全域多項式変更列における普遍環ねじれと幾何点対冪零試験点の語長分離（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md)・[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md)）

- **局所観測と大域挙動の乖離 1（小素数・素数冪ねじれによる普遍語長の増加）**: アフィン一次系（$d = 1, s = 1$）では体係数なら語長上限は $N$（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §4.1 式 `(3)`）、$D_N = (N^2 + 1)!/2 \in R^\times$ となる環（全 $\mathbb{Q}$-代数および標数が $p > N^2 + 1$ の素数である全環）なら $B_{[R]}(N, m, 1, 1) \le N^2$ が成り立つ（同 §4.15 式 `(5l)`）。しかし $N = 3, m \ge 6$ では三角数下界 $b_3 = 6$ を破り、$6 \notin R^\times$ のとき整数普遍環上の $\mathbb{Z}/6\mathbb{Z}$ ねじれ（剰余標数 2 または 3 で生存）により $B_{[R]}(3, m, 1, 1) = 7$ へ増加する（同 §4.7–§4.11 式 `(5d), (5h)`）。また等標数（$\mathbb{Q}$ と全 $\mathbb{F}_l$）で十分でも $\mathbb{Z}/p^2$ で破綻する系が存在し（同 §0.4）、小素数 $p \le N^2 + 1$ の素数冪ねじれが本質的に効く（同 §4.16 式 `(5o)`）。
- **局所観測と大域挙動の乖離 2（非線形操作での幾何点対二重数の超多項式分離）**: 代数閉体係数・一次以下残差・次数 $\le d$ の 3 変数系では、1 操作なら幾何点 $B_{\mathrm{red}}$ もスキーム $B_{\mathrm{sch}}$ もともに $\Theta(d^4)$ だが（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §7.12）、2 操作以上では幾何点が 1 手以内で安定する系（$B_{\mathrm{red}} \le 1$）に制限しても、二重数試験点 $B_1$ の最大値 $J(d)$ は標数 0 を含む全標数で $J(d) = d^{(1/2 + o(1))d}$ に達する（同 §7.14–§7.15 式 `(14r')`）。また二次操作（$d = 2$）では 1 操作の幾何点でも 4 変数ごとに指数の塔が 1 段伸びる下界が成り立つ（同 §6.5 式 `(12e)–(12f)`）。
- **未解決課題**: [n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) では、アフィン一次系の普遍語長上界 **予想 A**（全 $N, m \ge 1$ で $B_{\mathrm{univ}}(N, m, 1, 1) \le N^2$；最初の未決は $N = 4$、対象素数 $p \le 17$ の素数冪ねじれ：§8.1）および二次操作の指数の塔上界 **予想 Q**（$B_{\mathrm{univ}}(N, m, 2, 1) \le E_{CN}$：§8.2）が残されている。あわせて、標数 0 の 3 変数 2 操作系における幾何点語長 $B_{\mathrm{red}}$ が $d$ の多項式か超多項式かの決定、$B_{\mathrm{red}} \le 1$ での $B_{\mathrm{sch}}$ 対 $B_1$ の比較（同 §8.3）、ならびに全域多項式操作の一様語長の明示的数量評価が未解決である（[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 問題 24.8 前半、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §6.2 問題 6.5）。

### 設定 C：ガード付き操作・非冪等生存領域における永久安全性と退路維持（$\mathrm{AG}\,\mathrm{EF}$）の決定可能性分類（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §3・[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 命題 24.7・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §5.1）

- **局所観測と大域挙動の乖離**: 全域多項式操作には普遍有限語長 $B(N, m, d, d_0)$ が存在するのに対し（[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 定理 24.3）、$\mathbb{Z}^2$ 上の順序ガード付き 1 操作（同 命題 24.7）や等式ガードを 1 本加えた 2 操作（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §3.1 反例 G）でも初期値非依存の一様語長が崩壊し、非負整数アフィン更新と零/非零分岐では判定不能となる（同 §3.1）。また実根基 Positivstellensatz 証明書は $I = (x^2),\ B(x) = -x \ge 0$ のように冪零ジェット $x^* = \varepsilon$ で破綻する偽の安全証明を許す（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §5.1 反例 5.1e）。さらに 2 段単位イデアル法による永久退路維持 $\mathrm{AG}\,\mathrm{EF}\,\mathrm{Goal}$ は、第 1 段安定イデアル $I^{(1)}_{c, m_0}$ が冪等元で生成される場合に限り閉補空間 $\mathrm{Viable}_c = V(1 - e_c)$ へ還元できるが（同 定理 5.1d(2)）、冪等生成が破れると生存領域 $X_c \setminus \mathrm{Trap}_c$ は真の準アフィン開部分スキームとなり既存の閉イデアル反復が適用できない。
- **未解決課題**: 有限制御・ガード付き操作族における「一様語長存在」「初期値依存の停止（決定可能）」「有理 $LDL^\top$ SOS 等による冪零ジェット保存証明と CEGAR の有限段停止」「判定不能」のシャープな代数的分類（[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 問題 24.8 後半、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §6.2 問題 6.5）、および冪等生成でない一般の準アフィン生存領域 $X_c \setminus \mathrm{Trap}_c$ に対する $\mathrm{AG}\,\mathrm{EF}\,\mathrm{Goal}$ 判定条件の決定。

## 3. 既解決の範囲と既存理論との差別化

以下は前提（既知）とし、再証明や言い換えの対象にしない。

- **既存のモデル検査・静的解析・古典代数幾何の言い換え**: 有限状態モデル検査の CTL/LTL、通常の Noether 性による非構成的停止証明、古典 Kähler 微分 $\mathrm{Tor}_1$ による滑らかさ判定、実根基 SOS のみの再記述は新規性なしとみなす（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) 命題 4.5・反例 5.1e により、古典 Kähler 微分や実根基 SOS が退化実装・冪零ジェット違反を見逃す反例は確認済みである）。
- **既解決の特殊範囲**: 多項式変更列側（設定 B）では、定理 24.3 の存在算法上界と $m$ 非依存の木高さ上界 $U(N, d, s)$（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) §7.2）、単一操作および体係数アフィン系の語長 $D - 1$（同 §4.1）、$N \le 3$ の整数上アフィン語長の完全決定（$B_{[R]}(3, m, 1, 1) = 7\ (m \ge 6,\ 6 \notin R^\times)$：同 §4.11 式 `(5h)`）、$D_N \in R^\times$ 環上の $N^2$ 上界（同 §4.15 式 `(5l)`）、および $N = 1, 2$ と $N = 3$ 単一操作の非線形語長（同 §2・§7.12）を出発点の既知事実とする。退化分離・退路判定側（設定 A・C）では、$Q_\omega$ による $\nu \le 2$ の 4 類型と導来余接の 1 次退化公式（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §§4.4–4.5 定理 4.4・4.6）、および冪等生成イデアルでの 2 段 $\mathrm{AG}\,\mathrm{EF}$ 判定（同 §5.1 定理 5.1d(2)）を既知事実とする。
- **特殊例への制限の禁止**: 体係数のみ（特に標数 0 のみ）、具体点（被約スキーム・根基）のみ、1 変数切断環 $k[t]/(t^{r+1})$ のみ、単一操作のみ、冪等生成の閉生存領域のみに制限せず、**正標数・素数冪ねじれを含む一般の可換環（$\mathbb{Z}$ を含む）、多方向・高次の冪零試験点（非被約スキーム構造）、複数操作の非線形合成、およびガード付き・準アフィン生存領域**の一般性を保つ。

## 4. 初期の対立仮説（検算前に判別入力を定める出発点）

単一の仮説に固定せず、次の 3 つの対立仮説を比較し、D1 で予測が分かれる判別入力を定めてから検証を始める。

- **仮説 H1（冪零試験点と導来障害による統一説）**: 設定 A（退化・休眠配線と健全冗長性の分離）、設定 B（普遍環ねじれ・幾何点対二重数の語長分離）、設定 C（冪零ジェット保存の安全証明・準アフィン生存領域での $\mathrm{AG}\,\mathrm{EF}$）を共通に支配する代数的・導来幾何的不変量（高次ジェット障害・Kuranishi 構造・普遍イデアル列のねじれ指数）が存在し、分離に必要な最小試験代数・語長上界の転移・ガード付き系の決定可能性条件が同一の構造条件で特徴づけられる。
- **仮説 H2（直交成分・試験代数階層による臨界分類説）**: 局所的な高次退化分離（設定 A）、全域多項式操作における幾何点対冪零試験点の語長成長と素数冪ねじれ（設定 B）、ガード付き・準アフィン系の到達可能性と停止性（設定 C）は独立した成分に分かれるか、あるいは変数数 $N$・操作数 $m$・次数 $d$・標数 $p$・冪零次数 $r$・ガードの代数的構造に関して鋭い臨界条件を持ち、新しい不変量で分類できる。
- **仮説 H3（超多項式下界・有限検査不可能性説）**: 具体点全実行や 1 変数ジェット・根基証明書では見抜けない退化・休眠バグや高次障害を、変数数・次数・標数にわたり一様に小さい試験代数や多項式語長で遮断することは一般には不可能であり、許容する操作クラス（非線形次数・ガード・環のねじれ）と必要な試験代数の次元・検査語長・判定不能領域のあいだに普遍的な下界または不可能性関係が成り立つ。

## 5. 達成条件と横断チェック対象

- **共通達成条件**: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) の「大定理の予想」認定の 7 条件すべてを満たし、独立 3 レーン査読すべてで `No major findings` を得ること（逆向きの証明・線形化・未証明箇所の 1 点集約は必須とせず、アブレーションで直交性を確認した 2 成分型も許容する）。
- **固有の達成要件（以下をすべて満たすこと）**:
  1. **一般性の保持（特殊例への制限の禁止）**: 予想の主張は、体係数のみ・標数 0 のみ・具体点（被約スキーム）のみ・1 変数切断環のみ・単一操作のみ・冪等閉生存領域のみといった狭い設定に制限せず、正標数・素数冪ねじれを含む一般の可換環、多方向・高次の冪零試験点、複数操作の非線形合成、ガード付きまたは準アフィン生存領域を含む AAT の語彙（Atom、Law、実現、変更、観測、抽象化）で自然に記述されていること。
  2. **複数領域の未解決課題への実質的適用（一方向埋め込みの禁止）**: 設定 A（$\nu \ge 3$ 高次障害の層別化・休眠配線分離の最小冪零試験族）、設定 B（[n1037](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) 予想 A・予想 Q・標数 0 の 3 変数 2 操作での幾何点対二重数分離・[第 24 章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 問題 24.8 前半）、設定 C（ガード付き操作の決定可能性・CEGAR 停止分類・準アフィン生存領域での $\mathrm{AG}\,\mathrm{EF}$）のうち、**少なくとも 2 つの設定の既存の未解決課題**が、確定する予想（またはアブレーションで直交性を確認した対）によって具体的に前進すること。ある特殊問題を別設定に埋め込んで再現しただけでは完了とみなさない。
  3. **ソフトウェア工学への実質的影響**: 自動検証・CI および AI 駆動開発において、① すべての具体テストを通過するモック退化・例外握り潰し・複数 PR 分割の休眠バグを、正当な多層防御（複式簿記や冗長検証など）を誤検知せずに遮断するための有限検査（冪零プローブと検査語長上限）の設計基準、および ② 条件分岐・状態遷移ガードを持つ運用系で永久安全性と常時退路（デッドロック・退路喪失の不在）を有限検査できる条件と不可能な条件の判別基準が、固定した費用・判定規則のもとで予想から具体的に導けること。
- **横断チェック対象**: [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の第 1 問・第 2 問（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §4.2・§12.6 の独立平方零試験 `O14`、[n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md) §2 `G1–G10` のジェット復元）、第 8 問（[G-145](G-145-aat-lifting-comparisons-and-migration-gluing.md)：非同期移行・再生資源における退路維持と貼り合わせとの役割分担）、第 9 問（混合標数・算術ねじれギャップ）、および [G-143](G-143-aat-future-equivalence-and-preemptive-choice.md)（[レポート](../reports/G-143-aat-future-equivalence-and-preemptive-choice.md) §29.2 の変更列の延長性 $\mathcal{E}$・§35.7 の桁損失 $\lambda(\Delta)$ との関連）。
