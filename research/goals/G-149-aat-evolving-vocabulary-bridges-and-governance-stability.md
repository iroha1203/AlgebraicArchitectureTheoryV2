# G-149-aat-evolving-vocabulary-bridges-and-governance-stability — 動く語彙・担体の同一性追跡・普遍最小共通拡張と自己更新検証の安定性

- `id`: `G-149-aat-evolving-vocabulary-bridges-and-governance-stability`
- `status`: `completed`
- `research mode`: `conjecture-discovery`
- 実行スキル: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md)
- 親プログラム: [n1040（AAT・SHIGUREが解くべき10の問題）](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 10 問（動く語彙・担体と自己更新する検証の安定性）
- tracking Issue: [#8641](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641)（`Discovery Loop: G-149-aat-evolving-vocabulary-bridges-and-governance-stability`）
- 成果物: `research/reports/G-149-aat-evolving-vocabulary-bridges-and-governance-stability.md`

## 1. 研究目的と中心の問い

> **長期に進化するソフトウェアでは、固定された語彙の上で状態が動くだけでなく、Atom や担体そのものが分裂・合流し、異なる語彙を持つ外部体系との接続が求められ、さらには検証規則自身が次世代の検証器を承認・更新していく。語彙と担体の分裂・合流（特に固定化群がジャンプする非簡約作用）をまたいで有限の履歴から個体と比較の同一性をいつ復元でき、異なる語彙の二体系を端点の持ち上げ・観測・費用・比較を保って結ぶ普遍的な最小共通拡張はどう構成でき、自己更新・相互認証する検証網はいつ暴走や突然の不連続崩壊を免れるか。**

既完了の [G-143](G-143-aat-future-equivalence-and-preemptive-choice.md)〜[G-146](G-146-aat-degenerate-separation-and-finite-word-bounds.md) および並列に進める [G-147](G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md)・[G-148](G-148-aat-law-identification-privacy-and-abstraction-synthesis.md) が、いずれも固定された語彙・固定された検証規則の上での変更・観測・移行・コストを扱うのに対し、本 GOAL では**担体・台プロファイル・語彙（理論 $\mathbb{T}$）および検証器そのものが時間とともに変化・接続・世代交代する系**を対象とし、特殊例に制限しない一般の **大定理の予想** を発見・確定することを目的とする。なお同じ [n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) を参照する [G-145](G-145-aat-lifting-comparisons-and-migration-gluing.md) が固定語彙上の非同期移行経路の貼り合わせ（§11.8・§14・§18）を扱ったのに対し、本 GOAL は担体分裂合流と非簡約群商上の個体・比較降下（§2・§6.6・§17）を扱う点で明確に役割を分担する。

**解法に用いる数学的枠組みは事前に固定しない。** [n1040 §3](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の制限米田関手 $\Phi$ の動く圏族への拡張も初期仮説の一つにとどめ、非簡約群による商スタックの降下不変量、ind-/pro-表示と理論スパン $\mathbb{T} \to \widetilde{\mathbb{T}} \leftarrow \mathbb{T}'$ の 2-普遍性、非線形 Perron–Frobenius スペクトルと相互認証網の不動点分岐を含め、検証と反証の過程で複数領域をより自然に貫く別の不変量や構造が得られれば、それを採用してよい。

## 2. 出発点となる 3 つの設定と既知の乖離例

次の 3 つの異なる設定において、各時点のスナップショット・固定有限接続族・局所合格率だけを見れば安定しているように見えるにもかかわらず、分裂合流の履歴・異種語彙間の端点持ち上げ・検証網の世代交代において同一性喪失や不連続崩壊が生じる具体例を出発点とする。

### 設定 A：担体・台プロファイルの分裂合流における個体・比較追跡と非簡約群商降下（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md)・数学本文第 3・6・7・10・13 章）

- **局所観測と大域挙動の乖離 1（時点別個体数・低精度合流木像での履歴喪失）**: 担体が分裂・合流する系では、各時点の個体数だけを追跡すると合流の深さが失われ（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §2 `A1–A4`）、さらに出力 5 個体の合流木に対しては 3 桁までの低精度代数射が整合しても真の 1 桁個体割当が 1 つも存在しない現象が生じる（同 §6.6.6 `W16`）。
- **局所観測と大域挙動の乖離 2（簡約群商での復元成功と固定化群がジャンプする非簡約群商の壁）**: 周期軌道や局所観測からの比較・同一性再構成（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §17.1–§17.2 北極星候補 Ⅰ の $(1) \Leftrightarrow (2) \Rightarrow (3)$ に対する逆向き $(3) \Rightarrow (2)$）は、有限対角スタック（同 §8.16 `G23`）、fppf gerbe（同 §17.5 `G28`）、および標数 0 の簡約群 $\mathrm{GL}_d$ 商（同 §17.6 `G29`）では成立するが、閉軌跡で固定化群の次元がジャンプする非簡約群作用（たとえば標数 0 の加法群商 $[\mathbb{A}^m / \mathbb{G}_a]$ で $x = 0$ において固定化群が拡大する系）では簡約不変量による分離が破綻する（同 §17.7）。
- **未解決課題**: 固定化群がジャンプする非簡約群作用に対する [n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §17.1・§17.7 **北極星候補 Ⅰ** の $(3) \Rightarrow (2)$（最小未決標的は標数 0 の $[\mathbb{A}^m / \mathbb{G}_a]$）と明示的先読み窓上界、および複数入力木の積から 3 個体以上の出力合流木への低精度像一致において深さ和置換版の `W14` 型精度上界が成り立つかという問題（同 §6.6.7）が未決である。あわせて数学本文では、台プロファイルとフレームが変動する一般実現族のスタック / ind-pro 表示と fppf 降下（descent）（[第 6 章](../../docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md) 問題 6.11）、関係・部分定義域・無限担体を持つ一般実現方式での全状態射と比較射の幾何的表示（[第 7 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md) 問題 7.13）、無限宣言系の局所分裂複製実現における単一開被覆上の同時分裂と選択データ（witness）の降下分離（[第 10 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md) 問題 10.11）、ならびに有限断片からの大域モデル・台の回復と非可算図式の高次 $R^p\!\lim$・非全射制限塔の写像錐（[第 3 章](../../docs/aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md) 問題 3.9、[第 13 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md) 問題 13.10）が残されている。

### 設定 B：異種語彙を結ぶ普遍最小共通拡張理論と許容変更・無限セル診断の完全性（[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md)・数学本文第 8・12・16 章・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)）

- **局所観測と大域挙動の乖離**: 異なる語彙を持つ 2 つの理論 $\mathbb{T}, \mathbb{T}'$ を共通の拡張理論 $\mathbb{T} \xrightarrow{u} \widetilde{\mathbb{T}} \xleftarrow{v} \mathbb{T}'$ で接続するとき、安易に等式や接続公理を足すとモデル関手 $u^*, v^*$ に沿って端点の実現が持ち上がらなくなり（たとえば指定元 $c \ne d$ を持つ 2 点モデルが $c = d$ を加えた拡張理論へ持ち上がらない例：[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) §E.5）、また名前付き接続を固定した有限族内の最小元（同 命題 E.7）は任意の拡張理論にわたる普遍的最小性を与えない。同様に、意味的に許容される変更 $\mathrm{Adm}_H$ に対して、構文生成候補を一次以下に制限すると整数環 $\mathbb{Z}$ 上の自然な二次写像 $x \mapsto x^2$（対象）が欠落し、同じ変更を生成する複数の規則名間の比較生成元を欠くと比較射が欠落する（[第 8 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) §8.1 例 8.3・§8.2 問題 8.10）。
- **未解決課題**: 任意の 2 理論 $\mathbb{T}, \mathbb{T}'$ に対し、端点の持ち上げ・保持すべき観測・一段変更の費用・比較射の同一視を保ったまま両体系を結ぶ**普遍的な最小共通拡張理論（ブリッジ理論）$\widetilde{\mathbb{T}}$** の存在条件と構成法（[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 問題 E.1〔§E.1・§E.5〕）、ならびに意味的許容変更 $\mathrm{Adm}_H$ に対する構文生成系 $\mathrm{Syn}_H$ の完全性と正規形（[第 8 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) 問題 8.10）が未解決である。あわせて、非自明な係数輸送を持つ一般関係係数・無限セル系における障害の零性反映条件（[第 16 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 問題 16.17）、巡回操作族を越える変形・障害比較（[第 12 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md) 問題 12.12）、および非有界導来スタック上の大域分割 Lie 変形と高次単体上の $(\infty, 2)$-Lax コヒーレンス（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §6.2 問題 6.1・問題 6.5 前半）が残されている。

### 設定 C：次世代検証器を自己選択する系の成長・周期分類と相互認証網の不連続崩壊（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md)）

- **局所観測と大域挙動の乖離 1（後任検証器選択における周期実現の計算不能二分法）**: 検証規則や開発主体自身が次世代の検証器を選択できる系では、一件あたり履歴説明ビット数（対数費用）の漸近成長は $n\log\rho_i + j_i\log(n + 1) + O(1)$ の形に従う一方（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §8.1）、固定した指数成長率 $\rho = \lambda = 2^{a/p}$ に対して周期 $d$ を実現できるかの判定は「肯定例が皆無か、最小周期 $d$ 対 $dP$ の約束下でも $\Pi^0_1$ 完全か」の鋭い二分法を示し（同 §8.14 `Ⅱi`）、成長率 $\sqrt{2}$ は終端報酬比 `(22o)` を通じて最小周期 4（および 2）で実現されるものの周期 1 で実現可能かが未決として残る（同 §8.14 `Ⅱh`）。
- **局所観測と大域挙動の乖離 2（相互認証ネットワークの 1 次相転移による突然の全崩壊）**: 複数の検証規則が互いの正当性を相互認証する有限自己変更表では、外部合格密度 $p$ を連続的に下げていくと、臨界密度 $p_c = 27/32$ を割った瞬間に生存する認証核の割合が $2/3$ から $0$ へと不連続にジャンプし、局所的には大半の検査が通っている状態から前触れなく検証網全体が崩壊する（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §2.2・§§11.3–11.4 `P12–P14`）。
- **未解決課題**: 後任検証器選択における極限成長率 $\sqrt{2}$ が周期 1 を許すか（同値な確率制御での終端報酬比 $\sqrt{2}$ 実現可否）を問う **`Ⅱh / (22o)`** と `Ⅱi` における空集合対 $\Pi^0_1$ 完全の明示的判別条件（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §8.14）が未決である。あわせて、自己更新・相互認証する検証ネットワークが暴走や $p_c = 27/32$ 型の 1 次不連続崩壊を起こさず安定に世代交代できるための配線・外部固定基準・冗長度の必要十分条件（同 §2.2・§6・§§11.3–11.4 `P12–P14`）の決定が残されている。

## 3. 既解決の範囲と既存理論との差別化

以下は前提（既知）とし、再証明や言い換えの対象にしない。

- **既存のスキーマ移行・制度論・ランダムグラフ浸透理論の言い換え**: 固定語彙上の単なる型変換や DB スキーマ差分の定性的分類、有向グラフの強連結成分分解、あるいは標準的な $k$-core 浸透閾値の既知計算の用語置換は新規性なしとみなす（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §17.7 の非簡約群商 $[\mathbb{A}^m / \mathbb{G}_a]$ における固定化群ジャンプや、[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) §E.5 の端点持ち上げ障害と費用・2-射保存、[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §8.14 `(22o)` の終端報酬比と周期の双方向対応は、それらの既存枠組みでは捉えられない構造である）。
- **既解決の特殊範囲**: 設定 A では、有限 sort・有限単項線形実現の Grassmann 表示（[第 6 章](../../docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md) 定理 6.12）、有限担体・有限宣言での局所分裂複製実現の Zariski 降下（[第 4 章](../../docs/aat/algebraic_geometric_theory/part_2/chapter_4_coefficient_realizations.md) §4.5、[第 10 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md) §10.1）、単一入力木から任意出力木への必要精度評価 `W14` および入力木積から 2 個体出力木への評価 `W15`（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §6.6・§6.6.5）、ならびに有限対角スタック `G23`・fppf gerbe `G28`・標数 0 簡約群 $\mathrm{GL}_d$ 商 `G29` における周期比較再構成（同 §8.16・§§17.5–17.6）を既知事実とする。設定 B では、名前付き接続を固定した有限移行族における最小接続集合 $\partial_G M$ と表示同型下の費用保存（[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 命題 E.7）、および有限自由整数係数での指定障害零性反映（[第 16 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 定理 16.29；有限 1 次元 nerve・定数自由係数での Lean 形式化は並走する [G-132](G-132-aat-visible-cycle-reflection.md) の対象）を既知事実とする。設定 C では、後任選択の履歴説明ビット数の漸近成長一般形 $n\log\rho_i + j_i\log(n+1) + O(1)$ と 4 欄相互認証表での $p_c = 27/32$ 崩壊計算（[n1034](../../docs/note/n1034_universal_limits_of_observation_and_change.md) §8.1・§§11.3–11.4）を出発点の既知事実とする。
- **特殊例への制限の禁止**: 固定担体・固定語彙のみ、有限対角または簡約群作用（固定化群次元が一定・閉軌道分離が既知の範囲）のみ、名前付き接続を固定した有限族のみ、あるいは世代交代しない静的検証器のみに制限せず、**分裂・合流や固定化群ジャンプを含む動的担体、異種理論間の普遍共通拡張、および次世代検証規則を自己選択・相互承認する動的検証系**の一般性を保つ。

## 4. 初期の対立仮説（検算前に判別入力を定める出発点）

単一の仮説に固定せず、次の 3 つの対立仮説を比較し、D1 で予測が分かれる判別入力を定めてから検証を始める。

- **仮説 H1（動的語彙・検証系の降下と安定性による統一説）**: 設定 A（分裂合流・非簡約群商における個体と比較の履歴再構成）、設定 B（端点・観測・費用・比較を保つ異種語彙間の普遍最小共通拡張 $\widetilde{\mathbb{T}}$）、設定 C（自己更新・相互認証する検証網の周期安定性と崩壊回避）を共通に統制する高次降下・不動点安定性条件が存在し、有限履歴窓からの同一性追跡可能性、最小ブリッジ理論の普遍構成、および世代交代する検証系の無崩壊条件が統一的に特徴づけられる。
- **仮説 H2（直交成分・固定化群ジャンプと認証相転移の臨界分類説）**: 非簡約群作用・無限表示における同一性と降下（設定 A）、異種理論間の普遍最小ブリッジ拡張と構文完全性（設定 B）、および自己更新検証器の成長周期・相互認証網の相転移（設定 C）は独立した成分に分かれるか、あるいは固定化群次元の跳び・許容変更の非線形次数・後任選択の代数次数・相互認証グラフの次数分布に関して鋭い臨界条件（有限窓復元対復元不能、連続減衰対 1 次不連続崩壊、周期実現可能対 $\Pi^0_1$ 完全）を持ち、新しい不変量で分類できる。
- **仮説 H3（動く語彙と自己承認における普遍的不可能性・外部基準不可欠説）**: 固定化群がジャンプする担体変容、共通語彙を持たない二体系の無損失最小接続、および外部固定基準を持たない純粋な相互認証・自己更新検証の安定化を有限の局所履歴や内部承認だけで同時に保証することは一般には不可能であり、同一性保持に必要な履歴・ブリッジ拡張の余剰自由度・検証網の崩壊を防ぐ最小外部固定核の密度のあいだに普遍的な下界または不可能性関係が成り立つ。

## 5. 達成条件と横断チェック対象

- **共通達成条件**: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) の「大定理の予想」認定の 7 条件すべてを満たし、独立 3 レーン査読すべてで `No major findings` を得ること（逆向きの証明・線形化・未証明箇所の 1 点集約は必須とせず、アブレーションで直交性を確認した 2 成分型も許容する）。
- **固有の達成要件（以下をすべて満たすこと）**:
  1. **一般性の保持（特殊例への制限の禁止）**: 予想の主張は、固定担体・固定語彙のみ・有限対角や簡約群商のみ・固定された名前付き接続族のみ・静的検証器のみといった狭い設定に制限せず、対象とする設定の一般性を保ったまま AAT の語彙（Atom、Law、実現、変更、観測、抽象化）で自然に記述されていること。
  2. **複数領域の未解決課題への実質的適用（一方向埋め込みの禁止）**: §2 の設定 A・設定 B・設定 C に掲げた既存の未解決課題のうち、**少なくとも 2 つの設定**が、確定する予想（またはアブレーションで直交性を確認した対）によって具体的に前進すること。ある特殊問題を別設定に埋め込んで再現しただけでは完了とみなさない。
  3. **ソフトウェア工学への実質的影響**: 長期運用システムおよび自律 AI 駆動開発において、① ドメイン概念やサービス担体が分裂・統合を繰り返しても版をまたいでエンティティと変更の同一性を有限履歴から追跡する設計基準、② 異なるドメインモデル・スキーマを持つ体系どうしを整合的に結ぶ最小ブリッジ仕様（または許容リファクタリング規則・診断の完全性）の構成基準、および ③ AI レビュアや CI 規則自身が次世代の検証ルールを更新・相互承認する体制で暴走や突然の信頼崩壊を防ぐガバナンス設計基準のうち、前進させた設定に対応する基準が固定した費用・判定規則のもとで予想から具体的に導けること。
- **横断チェック対象**: [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の第 1 問（[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) [レポート](../reports/G-143-aat-future-equivalence-and-preemptive-choice.md)：有限段逆極限と制限断片からの復元）、第 6 問・第 8 問（[G-145](G-145-aat-lifting-comparisons-and-migration-gluing.md) [レポート](../reports/G-145-aat-lifting-comparisons-and-migration-gluing.md)：固定語彙上の比較混合積 `(148)`・平坦個体輸送 `(162)–(163)` と本 GOAL の非簡約群商・異種語彙ブリッジとの役割分担）、および第 3 問（[G-146](G-146-aat-degenerate-separation-and-finite-word-bounds.md) [レポート](../reports/G-146-aat-degenerate-separation-and-finite-word-bounds.md)：報酬ハッキング・退化分離と自己更新検証ガバナンスの接続）。
