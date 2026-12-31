# G-147-aat-asymptotic-cost-and-arithmetic-batch-gap — 局所検査からの大域最小コスト近似と連続・局所緩和に対する離散整数バッチギャップ

- `id`: `G-147-aat-asymptotic-cost-and-arithmetic-batch-gap`
- `status`: `completed`
- `research mode`: `conjecture-discovery`
- 実行スキル: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md)
- 親プログラム: [n1040（AAT・SHIGUREが解くべき10の問題）](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 5 問（局所検査からの大域最小コスト近似）× 第 9 問（連続・局所緩和と離散整数実現のギャップ）
- tracking Issue: [#8626](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626)（`Discovery Loop: G-147-aat-asymptotic-cost-and-arithmetic-batch-gap`）
- 成果物: `research/reports/G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md`

## 1. 研究目的と中心の問い

> **全体を一度に扱えない大規模な実現族や離散整数上のシステムでは、有限箇所の局所ジェット検査・実数緩和・あらゆる素数冪でのモジュラ検査をすべて通過していても、大域環や整数 $\mathbb{Z}$ 上では一件あたりの最小実装・修復コストが本質的に乖離し、特定のバッチ件数でしか超過が消えない現象が生じる。限られた局所検査と有限件の同時試行から全域の一件あたり最小コストを精度保証付きで近似できる条件、実数および全素数冪緩和と離散整数実現のあいだの算術障害、ならびに超過コストを消すバッチ件数モノイドと必要ビット幅を、共通の数学的構造から決定できるか。**

既完了の [G-143](G-143-aat-future-equivalence-and-preemptive-choice.md)〜[G-146](G-146-aat-degenerate-separation-and-finite-word-bounds.md) が変更列の延長性・変更波及と並列承認・2-射持ち上げと移行経路・冪零退化分離と有限語長を扱い、並走する [G-148](G-148-aat-law-identification-privacy-and-abstraction-synthesis.md)・[G-149](G-149-aat-evolving-vocabulary-bridges-and-governance-stability.md) が最小介入による Law 同定・最適中間抽象の逆算および動く語彙・検証網の安定性を扱うのとは対象領域を分離する。本 GOAL では**試験場所・ジェット次数と並列バッチ償却による大域最小コスト近似**および**連続・全素数局所緩和と離散整数実現 $\mathbb{Z}$ のギャップ**を対象とし、特殊例に制限しない一般の **大定理の予想** を発見・確定することを目的とする。

**解法に用いる数学的枠組みは事前に固定しない。** [n1040 §3](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の制限米田関手 $\Phi$ も初期仮説の一つにとどめ、テンソル冪下界・三色グラフ不変量・有効誤差因子ジェット・$\overline{\mathrm{Spec}\,\mathbb{Z}}$ 上の算術修復 Tate–Shafarevich 障害・Arakelov 高さ・零次元サイクルの次数モノイドを含め、検証と反証の過程で複数領域をより自然に結ぶ別の不変量や閉包構造が得られれば、それを採用してよい。

## 2. 出発点となる 3 つの設定と既知の乖離例

次の 3 つの異なる設定において、有限箇所・局所ジェット・実数および全素数冪での評価では最適または可解に見えるにもかかわらず、大域の関数環・複数文字ペンシル・離散整数 $\mathbb{Z}$ 上の一件あたりコストや可解性で本質的な乖離が生じる具体例を出発点とする。

### 設定 A：複数文字・関数環上の漸近最小階数 `(92)` と並列バッチ償却（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md)・[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)）

- **局所観測と大域挙動の乖離 1（有限閉点集合と大域環のギャップ・5 方向への還元）**: 大域では一件あたり 832 行で最適実現できるにもかかわらず、いかなる有限閉点集合を取り直しても一件あたりの下界が $1, 1/3, 1/15, 1/255, \dots$ ずつ不足し続ける反例 `K18` があり、単純な有限閉点近似 `(W)` は反証されている（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §10.7・§12.7）。また有限定数体 $k = \mathbb{F}_q$ 上のバッチ漸近階数 $\mathfrak{r}_k(\mathcal{P}) = \inf_{b \ge 1} r_b^k(\mathcal{P})/b$ では、最大階数側は完全に解決し（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §§132–136 定理 276）、最小階数側も 4 部分空間以下（同 §7 定理 10）および 4 方向以下（同 §192 定理 367）は解決する一方、**3 列中の 5 方向 $\{u, v, u+v, w, w+v\}$ からなる階数 1 行線形行列**に制限した時点で一般の漸近最小階数問題 `(92)` と同値になる（同 §189 定理 363・§§189–193）。
- **局所観測と大域挙動の乖離 2（単一元・普遍リストへの同値集約とテンソル冪下界の臨界）**: 極大イデアルの 3 乗が零となる有限局所環 $B$ 上で単一元の対角反復 $f I_n$ の漸近内的階数率 $\inf_{n \ge 1} \iota_B(f I_n)/n$ が $1/2$ か $1/2 + 10^{-82}$ 以上かを分ける約束判定や、単一の普遍有限リストの近似だけで一般の `(92)` 全体と同値になる（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) 定理 194・200・342）。また各素数での値 $\mathfrak{r}_{\mathbb{F}_p}(\mathcal{L})$ 自体は一様に任意精度で計算可能であっても、素数 $p$ ごとの有理性判定が $\Sigma^0_2$ 完全となる整数係数リストが存在し（同 定理 201）、さらに既知のテンソル冪型下界が全入力で真値に届くかどうかは付随する三色グラフで $a(G_X) = 3 \Rightarrow h(G_X) = 3$（有限定数体 $k = \mathbb{F}_q$ 上の $h(G_X) := \mathfrak{r}_k(P_{G_X})$）が成り立つかと同値になる（同 §§165–168 定理 327・定理 329）。
- **未解決課題**: 2 文字線形ペンシルおよび 3 列 5 方向 $\{u, v, u+v, w, w+v\}$ の階数 1 行線形行列を共通の最小舞台とする有限定数体 $k = \mathbb{F}_q$（および一般の定数体）上の漸近最小階数 $\mathfrak{r}_k$ の一様近似可能性 **Part A `(92)`**（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §15.5、[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §1.1・§6.1）が未決である。特に三色グラフ条件 $a(G_X) = 3 \Rightarrow h(G_X) = 3$（同 定理 329）の成否とバッチ償却下界の完全性の決定が最初の試金石となる。

### 設定 B：局所ジェット半径 `(91)` の爆発と離散修復横断数の大域近似限界（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)・[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)・[第 11 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)）

- **局所観測と大域挙動の乖離 1（原点全次数一致からの局所環乖離と指数半径）**: 方程式 $tX^2 + X - I$ は、原点 1 箇所の全有限商 $k[t]/(t^N)$（形式展開 $k[[t]]$）では誤差 0 であるにもかかわらず、完備化前の局所環 $k[t]_{(t)}$ および大域環 $k[t]$ 上では任意のバッチ本数で誤差率 1 を残す（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §5.2 式 `(27)`）。また試験場所の選択半径 $r$ は記録ジェット半径 $L$ の選択へ還元できるものの（同 §1.2 定理 1・§118 定理 246）、精度 $\epsilon$ の近似に必要な局所ジェット半径が $\Theta(\epsilon^{-1})$（同 定理 228）さらには $\Theta(\epsilon 4^{1/\epsilon})$ まで指数増大する固定系が存在する（同 定理 344）。
- **局所観測と大域挙動の乖離 2（局所改善による大域二重悪化と離散横断の計算量障壁）**: ネットワーク配線に内部短絡を 1 本追加する局所最適化が大域均衡遅延を悪化させるだけでなく、その短絡への小幅な局所ペナルティ（レート制限）付加が均衡流を動かさないまま遅延をさらに悪化させる Braess 二重逆説が確認されている（[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.3 命題 3.3）。また修復可能な最小修正箇所数は双対障害ハイパーグラフの離散最小横断数 $\tau(\mathcal{H}_o)$ で特徴づけられる一方（[第 11 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) 定理 11.8、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §3.5 定理 3.6(3)）、一般のハイパーグラフ最小横断（最小ヒット集合）問題は NP 困難かつ対数近似困難性を伴う。
- **未解決課題**: 2 次元以下の Laurent 線形系（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §4）および 2 変数正則局所環での既知次数行列の因子次数評価（同 §119 定理 248；3 変数では反対称一次行列 `(760)` で破綻）を越えて、3 次元以上の有効ジェット半径・次数を選択する **Part B `(91)`**（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §15.5、[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §1.2・§119；設定 A の `(92)` と直交する第 2 成分）が未決である。あわせて、局所近傍読解から大域の離散最小横断数 $\tau(\mathcal{H}_o)$ を精度保証付きで近似できる構造条件の決定が残されている。

### 設定 C：連続・全素数冪緩和と離散整数実現 $\mathbb{Z}$ の算術ギャップ・達成件数モノイド（[n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md)・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)・[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)・[n1033](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)・[第 14 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md)）

- **局所観測と大域挙動の乖離 1（全素数冪・全有限次数・実数で解けて $\mathbb{Z}$ で破綻する非線形 Law）**: 頂点・矢・次元・公開射影を固定した整数係数の二次以下の図において、$\mathbb{Z}$ 上の任意の単一有限次数、全素数の積 $\prod_\ell \mathbb{Z}_\ell$ 上の全次数、および実数 $\mathbb{R}$ 上の全次数のすべてで整合する比較が存在するにもかかわらず、$\mathbb{Z}$（または $\mathbb{Q}$）上の全次数に共通の比較の存在が計算可能な木の無限路（$\Sigma^1_1$ 完全）と同値になる系が存在する（[n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md) §16.8 式 `(16.8)–(16.9)`）。
- **局所観測と大域挙動の乖離 2（局所超過ゼロでも任意の加法部分モノイドが現れるバッチ件数）**: 正の元を含む任意の加法部分モノイド $S \subseteq \mathbb{N}$（たとえば $S = \langle 4, 7 \rangle$ や $S = 2\mathbb{N}$）に対し、単一の整数係数斉次二次式観測表 $Y$ が構成でき、$\mathbb{R}$・任意の素数の $\mathbb{Z}_p, \mathbb{Q}_p$・任意の正標数可換環では 1 件ごとに余分な状態 0 で極限コスト $c_0$ を達成するのに、$\mathbb{Z}$ および $\mathbb{Q}$ 上では $l$ 件同時バッチの超過状態数が $\delta_S(l) = l - \max\{j \le l : j \in S\}$（$S = \langle 4, 7 \rangle$ なら 17 件で 1 行超過し 18 件以上で消失）となる（[n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md) §§15.12–15.13 式 `(15.13)–(15.16)`）。さらに混合標数のねじれ拡大（[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) §6.3.4 `C19`）や線形定義域の非平坦係数変更（[第 14 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) §14.6 例 14.14）でも整数と剰余体の乖離が生じる。
- **未解決課題**: $\overline{\mathrm{Spec}\,\mathbb{Z}}$ 上の非線形多項式 Law 系における局所大域原理の不成立を分類する**算術修復 Tate–Shafarevich 障害**と高次 Arakelov / Faltings ビット幅評価（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §6.2 問題 6.3、[n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md) §16.8）、および整数観測表 $Y$ から超過ゼロ達成件数モノイド $S_d(\mathbb{Z}, Y) \subseteq \mathbb{N}$ の最小生成系を決定する **§15.13 逆問題**が未解決である。あわせて、混合標数ねじれ拡大の分裂 **`C19` / `G3`**（$d_* = 2\ell - 1,\ \ell \nmid h$、最初の未決標的は $\ell = 3, d_* = 5$：[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) §6.3.4、[n1033](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) §4.1）と、選言・非線形存在量化で指定した部分操作定義域（非平坦商を含む）における理論引き戻しと任意の係数変更の交換条件（[第 14 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) §14.5 問題 14.11）が残されている。

## 3. 既解決の範囲と既存理論との差別化

以下は前提（既知）とし、再証明や言い換えの対象にしない。

- **既存の連続緩和・線形計画・単一素数モジュラ検査の言い換え**: 通常の LP 緩和と整数計画の丸め誤差一般論、単体法・劣モジュラ最小化の既存近似率の再記述、あるいは体上の通常の行列階数や Hasse–Minkowski 定理（単一二次形式）の用語置換は新規性なしとみなす（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §5.2 および [n1036](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md) §15.13・§16.8 により、原点全次数展開や全素数冪・実数の同時可解性を通過してなお大域破綻や任意モノイドのバッチ超過が生じることは確認済みである）。
- **既解決の特殊範囲**: 第 5 問側では、試験場所選択 $r$ から記録ジェット半径 $L$ への還元（[n1035](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md) §1.2 定理 1・§118 定理 246）、最大階数側の一様計算（同 定理 276）、4 部分空間・4 方向以下の漸近最小階数（同 §7 定理 10・§192 定理 367）、ならびに 2 次元以下の Laurent 線形系の記録ジェット半径（同 §4）および 2 変数正則局所環における既知次数行列の誤差因子次数評価 `(754)`（同 §119 定理 248）を出発点の既知事実とする。第 9 問側では、分割パッチによる端数決済破綻（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) §§2.1・2.4 Lab 1・4）を含む**線形**整数系 $Ju = b$ の Smith 標準形・ねじれ階数公式 $m_{\mathrm{dec},\mathbb{Z}}^{\mathrm{der}} = m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}$ と線形ヤコビ格子の離散 Arakelov 高さ評価（[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.1 定理 1.1、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §2.6 定理 2.7）、および線形定義域の非平坦交差増分公式（[第 14 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) 定理 14.13・命題 14.15）を既知事実とする。
- **特殊例への制限の禁止**: 体係数のみ（特に代数閉体のみ）、線形整数方程式のみ、2 次元以下の Laurent 線形系・既知次数行列のみまたは 4 方向以下のペンシルのみ、バッチ本数 $b = 1$ のみに制限せず、**複数変数・5 方向以上を含む関数環および非線形多項式 Law、離散整数 $\mathbb{Z}$ と混合標数・非平坦係数変更、任意バッチ本数 $b \ge 1$ にわたる償却と達成件数構造**の一般性を保つ。

## 4. 初期の対立仮説（検算前に判別入力を定める出発点）

単一の仮説に固定せず、次の 3 つの対立仮説を比較し、D1 で予測が分かれる判別入力を定めてから検証を始める。

- **仮説 H1（局所大域償却閉包・算術障害による統一説）**: 設定 A（漸近最小階数 `(92)` のバッチ償却）、設定 B（局所ジェット半径 `(91)` と離散横断コスト近似）、設定 C（$\mathbb{Z}$ 上の局所大域ギャップとバッチ達成件数モノイド）を共通に統制する代数的・算術的不変量（テンソル冪閉包・零次元サイクル次数・算術導来障害類）が存在し、有限局所検査から大域の一件あたり最小コストと超過ゼロのバッチ単位・必要ビット幅を統一的に決定またはタイトに評価できる。
- **仮説 H2（直交成分・計算可能性臨界分類説）**: 定数体上のバッチ漸近最小階数 `(92)`（設定 A）、高次元局所環上の有効ジェット半径 `(91)`（設定 B）、および $\overline{\mathrm{Spec}\,\mathbb{Z}}$ 上の算術障害・達成件数モノイド逆問題（設定 C）は独立した直交成分に分かれるか、あるいは方向数（4 対 5）・Laurent 系の次元（2 対 3）・多項式次数（線形対二次以上）・素数ねじれに関して鋭い臨界条件（一様近似可能対指数爆発・決定不能）を持ち、新しい不変量で分類できる。
- **仮説 H3（普遍的近似下界・局所還元不可能性説）**: 有限箇所のジェット展開・全素数冪検査・実数緩和のいかなる有限組合せからも、一般の 5 方向以上または非線形整数 Law の大域一件あたり最小コストや整数可解性を一様に近似する計算可能上界は存在せず、許容する相互作用の次数・次元と必要な検査半径・バッチ本数・ビット幅のあいだに普遍的な下界または不可能性定理が成り立つ。

## 5. 達成条件と横断チェック対象

- **共通達成条件**: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) の「大定理の予想」認定の 7 条件すべてを満たし、独立 3 レーン査読すべてで `No major findings` を得ること（逆向きの証明・線形化・未証明箇所の 1 点集約は必須とせず、アブレーションで直交性を確認した 2 成分型も許容する）。
- **固有の達成要件（以下をすべて満たすこと）**:
  1. **一般性の保持（特殊例への制限の禁止）**: 予想の主張は、代数閉体のみ・線形整数方程式のみ・4 方向以下のみ・2 次元以下の Laurent 線形系のみ・単発実行（$b = 1$）のみといった狭い設定に制限せず、対象とする設定の一般性を保ったまま AAT の語彙（Atom、Law、実現、変更、観測、抽象化）で自然に記述されていること。
  2. **複数領域の未解決課題への実質的適用（一方向埋め込みの禁止）**: §2 の設定 A・設定 B・設定 C に掲げた既存の未解決課題のうち、**第 5 問（設定 A または B）と第 9 問（設定 C）の双方を含む少なくとも 2 つの設定**が、確定する予想（またはアブレーションで直交性を確認した対）によって具体的に前進すること。ある特殊問題を別設定に埋め込んで再現しただけでは完了とみなさない。
  3. **ソフトウェア工学への実質的影響**: ① 大規模コードベースにおいて、変更周辺の局所読解半径または同時シナリオ検証件数から大域の最小変更・修復コストを精度保証付きで見積もる（あるいは局所見積もりの限界を判別する）基準、および ② 連続近似・モジュラ単体検査を通過した設計が金額精算・固定精度量子化・離散資源割当などの実運用で大域破綻しないための最適バッチ処理単位・必要ビット幅・離散整合の判定基準が、固定した費用・判定規則のもとで予想から具体的に導けること。
- **横断チェック対象**: [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の第 2 問・第 7 問後半（[G-148](G-148-aat-law-identification-privacy-and-abstraction-synthesis.md)：双対観測価格近似 `I1 / B18` と最小横断数 $\tau(\mathcal{H}_o)$ を下げる最適中間抽象逆算との双対・役割分担）、第 3 問（[G-146](G-146-aat-degenerate-separation-and-finite-word-bounds.md) [レポート](../reports/G-146-aat-degenerate-separation-and-finite-word-bounds.md)：局所 Artin 試験幅と整数普遍環上の素数冪ねじれとの関連）、および第 4 問（[G-144](G-144-aat-change-containment-and-structural-decoupling.md) [レポート](../reports/G-144-aat-change-containment-and-structural-decoupling.md)：位置付き極小矛盾 `B1` と変更封じ込め半径 `(16.3)` との接続）。
