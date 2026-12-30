# G-144-aat-change-containment-and-structural-decoupling — 変更波及の封じ込め・並列統合容量・中間抽象による障害低減

- `id`: `G-144-aat-change-containment-and-structural-decoupling`
- `status`: `completed`
- `research mode`: `conjecture-discovery`
- 実行スキル: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md)
- 親プログラム: [n1040（AAT・SHIGUREが解くべき10の問題）](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 4 問（変更波及の封じ込めと並列統合容量）× 第 7 問後半（硬直化と中間抽象の構成）
- tracking Issue: [#8587](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8587)（`Discovery Loop: G-144-aat-change-containment-and-structural-decoupling`）
- 成果物: `research/reports/G-144-aat-change-containment-and-structural-decoupling.md`

## 1. 研究目的と中心の問い

> **同じ局所仕様を満たす系のあいだでも、一方では局所変更が有限範囲に留まり複数部門の変更を並列に統合できるのに対し、他方では変更が全域へ波及する。さらに、すべての 2 者間結合試験を通過する変更どうしが同時統合で不整合を起こし、最小費用の修正を反復することで次回の変更費用が増大する。変更波及の有界性、未知の接続先に対する有限試験による部品交換保証、閉路上の並列統合容量、および外部仕様を保ったまま修復障害を低減する中間抽象の存在条件と下界を、共通の数学的構造から決定できるか。**

[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) が単一実装に対する変更列の延長性と試験幅を扱ったのに対し、本 GOAL では複数モジュール間の結合・並列変更・構造変換に伴う障害を対象とし、特殊例に制限しない一般の **大定理の予想** を発見・確定することを目的とする。

**解法に用いる数学的枠組みは事前に固定しない。** 位置付き極小矛盾 `B1`、導来ブローアップ、超局所特異台、情報容量領域はいずれも有力な候補であるが、検証と反証の過程で複数領域を統一的に説明できる別の不変量や構造が得られれば、それを採用してよい。

## 2. 出発点となる 3 つの設定と既知の乖離例

次の 3 つの異なる設定において、局所的な観測が一致するにもかかわらず大域的な性質が異なる具体例を出発点とする。

### 設定 A：空間的な変更波及と未知接続先での部品交換（[n1029](../../docs/note/n1029_locality_of_irreversible_change.md)・[n1031](../../docs/note/n1031_irreversible_change_and_distributed_detection.md)・[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)）

- **局所観測と大域挙動の乖離 1（波及範囲）**: 必要記憶 0 ビット・局所常時可解という同一の局所条件を満たす遷移系でも、係数 $a = 2$ では 1 箇所の変更が有界半径に留まるのに対し、$a = 3$ では速度 1 で全域へ波及する（[n1029](../../docs/note/n1029_locality_of_irreversible_change.md) `(90)`）。また非線形制約の `(101)` や時間依存の許可変更（同 §9.1）では因果選択と全知選択の定数差の破綻や劣線形成長が生じ、非可換群上の移動（同 §9.2 の整数 Heisenberg 群）では波及半径が $\Theta(\sqrt{n})$ へ変わる（なお非可換群上の固定系における漸近記録容量の拡張は [n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §9.9 の開予想である）。
- **局所観測と大域挙動の乖離 2（部品交換と非単調性）**: 共有型に 3 値型が 1 つ入ると接続前の極小矛盾表 $\mathfrak{C}_b$ による判定が破綻し（[n1031](../../docs/note/n1031_irreversible_change_and_distributed_detection.md) §7.4a；導入は §2）、局所制約（`CHECK`）を緩和して許容行を 1 行増やすことで他部門の必要記録記号数（状態数）が増加する非単調現象が生じる（同 §9.6）。
- **未解決課題**: 3 値以上を含む一般の有限共有型（型数 $s$・値数 $q$・項数 $r$）において、任意の未知接続先に対する部品交換比較 $\preceq_\infty$ を有限の案数上限 $b \le B(s, q, r)$ で打ち切れるかという一様有限打切り条件 **`A13`**（[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) §1）、および非線形・時間依存・非可換配線における有界波及の特徴づけ。

### 設定 B：多部門の並列独立承認と閉路上の統合容量（[n1030](../../docs/note/n1030_the_cost_of_irreversible_integration.md)・[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)・[n1033](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)）

- **局所観測と大域挙動の乖離**: 個別の適合とすべての 2 者間結合試験（任意の真部分集合での可解性）を通過しても、接続グラフに閉路（三角形 3 部門・奇環）が含まれると同時統合で不整合が生じ（[n1031](../../docs/note/n1031_irreversible_change_and_distributed_detection.md) §9.1、[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 2）、独立承認に必要な情報量が増大する。たとえば [n1033](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) §7.1–§7.4（**`X1`**）では、各部門単独では 1 件 2 ビット以下で足りるのに 3 部門同時では少なくとも 1 部門で $\frac{1}{2}\log q - O(1)$ ビット以上を要し、三角形（$k = 3$）では全員共通率（$\log q$ 単位）の真部分集合下界 $1/2$ に対して構成値 $2/3$（総和で $3/2$ 対 $2$）の未解決差が残る。
- **未解決課題**: 閉路を含む接続グラフ上の相関統合容量の決定（[n1030](../../docs/note/n1030_the_cost_of_irreversible_integration.md) §6.6・§9.4、[n1033](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) §7.4 `X1`）、および位置付き極小矛盾 **`B1`**（極小矛盾・穿孔立方体障害 $\mathfrak{o}_d$・単項式 $\mathrm{Tor}_1$・消滅コホモロジー重み 0 部分の一致：[n1032](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) §5.1・§8.2）と、非交差変更の並列合成を与える局所変更証明書 `.pcc`（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §5.3・定義 5.3c・定理 5.3d）の交差変更に対するサイズ下界が、並列統合容量をどこまで決定するか。

### 設定 C：最小費用変更の反復による硬直化と、外部仕様保存の中間抽象（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md)・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)）

- **局所観測と大域挙動の乖離**: 毎回の変更で Law に適合する最小費用の修正を選んでも、一時仕様を完全に撤去した後の履歴依存（ヒステリシス）によって 0 次 Fitting 特異点へ移り次回の機能変更費用が `5.0x` へ増大する例（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 2、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) 定理 3.3）や、未完の段階移行による 3 世代混在停滞で完了系比 `21.0x` まで硬直化する例（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 4；あわせて Lab 1 の $\mathbb{Z}$-ねじれ累積）が生じる。一方、既存表現を経由するだけのラッパー追加（過剰抽象）では対応可能な要求次元の増分 $\Delta E = 0$ のまま不定性 $\Delta G = +k$ だけが増え（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) 定理 3.8）、実測の観測・修復費用が悪化する（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 5）。
- **未解決課題**: 一般の非線形・整数 Law 系に対し、外部の公開関係を保ちつつ（$\mathbf{R}\pi_*\mathcal{O} \simeq \mathcal{O}$）修復障害（最小横断数 $\tau(\mathcal{H}_o)$ や余核次元）を真に低減する中間抽象（非等長な導来ブローアップ中心 $Z^{\mathrm{der}}$ やセパレータ）が存在するための必要十分条件、およびその構成法と損益分岐の決定（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §3.5、問題 6.2・6.4）。

## 3. 既解決の範囲と既存理論との差別化

以下は前提（既知）とし、再証明や言い換えの対象にしない。

- **既存の静的指標・グラフ理論の言い換え**: 行数、循環的複雑度 `CC`、通常の最大流最小カット、木幅、Conway の法則の定性的記述の言い換えは新規性なしとみなす（[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 3 により、静的複雑度と実際の波及費用の順位が逆転する実例は確認済みである）。
- **既解決の特殊範囲**: 2 値共有型のみでの極小矛盾表、無閉路グラフ（木）上の統合容量、線形整数系の Smith 標準形による局所ねじれ計算、およびセパレータで完全に遮蔽された葉モジュールでの追加変更費用ゼロ（将来利子 $I_q = 0$：[n1026](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 3、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) 定理 3.7(1)）は出発点の既知事実とする。
- **特殊例への制限の禁止**: 2 値共有型のみ、一次方程式のみ、無閉路グラフのみ、単調制約のみ、匿名集計のみに制限せず、**3 値以上の共有型、閉路を持つ接続グラフ、非単調・非線形制約、整数または一般の可換環、候補識別あり**の一般性を保つ。

## 4. 初期の対立仮説（検算前に判別入力を定める出発点）

単一の仮説に固定せず、次の 3 つの対立仮説を比較し、D1 で予測が分かれる判別入力を定めてから検証を始める。

- **仮説 H1（共通障害による統一説）**: 設定 A（有界波及・一様有限交換）、設定 B（閉路上の並列統合容量）、設定 C（硬直化と中間抽象による障害低減）の 3 つを共通に支配する幾何的障害（位置付き極小矛盾 `B1`・特異台・導来余核の一般化）が存在し、その障害を低減する外部仕様保存の中間抽象の存在条件と、有界波及・有限交換打切り・最大並列統合容量が同一の構造条件で特徴づけられる。
- **仮説 H2（直交 2 成分・臨界分類説）**: 空間的な波及・未知文脈交換の有限性（設定 A）と、閉路上の並列統合容量・硬直化解消（設定 B・C）は独立した 2 成分に分かれるか、あるいは共有型の値数・制約の非単調性・閉路長・非線形次数に関して臨界点を持ち、その臨界条件を新しい不変量で分類できる。
- **仮説 H3（不可能性・下界関係説）**: 外部仕様を保ったまま、有界波及・未知接続先での一様交換・高い並列統合容量・硬直化回避を同時に満たす中間抽象は一般には存在せず、保存する自由度・セパレータの情報量・並列統合容量・移行時の増加費用のあいだに普遍的な不可能性または下界関係が成り立つ。

## 5. 達成条件と横断チェック対象

- **共通達成条件**: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) の「大定理の予想」認定の 7 条件すべてを満たし、独立 3 レーン査読すべてで `No major findings` を得ること（逆向きの証明・線形化・未証明箇所の 1 点集約は必須とせず、アブレーションで直交性を確認した 2 成分型も許容する）。
- **固有の達成要件（以下をすべて満たすこと）**:
  1. **一般性の保持（特殊例への制限の禁止）**: 予想の主張は、2 値共有型のみ・一次方程式のみ・無閉路グラフのみ・単調制約のみといった狭い設定に制限せず、3 値以上の共有型・閉路・非単調または非線形制約・候補識別ありを含む AAT の語彙（Atom、Law、実現、変更、観測、抽象化）で自然に記述されていること。
  2. **複数領域の未解決課題への実質的適用（一方向埋め込みの禁止）**: 設定 A（有界波及・`A13`）、設定 B（並列統合容量 `X1`・`B1`）、設定 C（硬直化と外部仕様保存の中間抽象）のうち、**少なくとも 2 つの設定の既存の未解決課題**が、確定する予想（またはアブレーションで直交性を確認した対）によって具体的に前進すること。ある特殊問題を別設定に埋め込んで再現しただけでは完了とみなさない。
  3. **ソフトウェア工学への実質的影響**: 複数チームまたは複数の AI エージェントによる並列開発において、① 全体を読まずに部品交換と並列統合を連鎖的な不整合なく行うためのモジュール接点（セパレータ）の設計・検証基準、および ② 対応可能な要求次元（$\Delta E$）を増やさない過剰抽象（ラッパー）と修復障害を低減する中間抽象を区別・選択する基準が、固定した費用・判定規則のもとで予想から具体的に導けること。
- **横断チェック対象**: [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の第 5 問（大域最小コスト近似と最小横断数 $\tau(\mathcal{H}_o)$）、第 6 問（抽象化と持ち上げ）、第 8 問（段階移行の資源上限と退路）、および [G-143](G-143-aat-future-equivalence-and-preemptive-choice.md)（[レポート](../reports/G-143-aat-future-equivalence-and-preemptive-choice.md) §29.2 の変更列の延長性 $\mathcal{E}$・§35.7 の桁損失 $\lambda(\Delta)$ との関連）。
