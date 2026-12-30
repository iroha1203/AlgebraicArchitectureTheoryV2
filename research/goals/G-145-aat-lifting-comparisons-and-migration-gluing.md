# G-145-aat-lifting-comparisons-and-migration-gluing — 抽象化に沿う合流・比較の持ち上げと資源・退路制約下の移行経路貼り合わせ

- `id`: `G-145-aat-lifting-comparisons-and-migration-gluing`
- `status`: `completed`
- `research mode`: `conjecture-discovery`
- 実行スキル: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md)
- 親プログラム: [n1040（AAT・SHIGUREが解くべき10の問題）](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 6 問（抽象化に沿う変更の持ち上げと複雑性の下界）× 第 8 問（資源と退路を守る移行経路の貼り合わせ）
- tracking Issue: [#8594](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8594)（`Discovery Loop: G-145-aat-lifting-comparisons-and-migration-gluing`）
- 成果物: `research/reports/G-145-aat-lifting-comparisons-and-migration-gluing.md`

## 1. 研究目的と中心の問い

> **個別の仕様変更は具体実装へ持ち上げられ、各部分の移行手順も局所的には最適かつ安全に見えるにもかかわらず、複数変更の合流・再同定（2-射）の合成や、一時資源上限・常時退路を伴う全体の段階移行では大域的な整合性が破綻し、中間層を細分しても消えない最小実装規模が強制される。抽象化に沿う変更と比較の一貫した持ち上げ可能性、細分不変な核の複雑性下界、および資源・退路・個体対応を保って全体の移行経路を貼り合わせるための最小保持データと必要予備資源を、共通の数学的構造から決定できるか。**

[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) が単一実装に対する変更列の延長性と試験幅を、[G-144](G-144-aat-change-containment-and-structural-decoupling.md) が空間的な変更波及・閉路上の並列統合容量・中間抽象による障害低減を扱ったのに対し、本 GOAL では**2-射・比較（自己同型・再同定）の合成を保つ抽象化と持ち上げ**、および**一時資源・再生資源・退路制約を伴う非同期移行経路の貼り合わせ**を対象とし、特殊例に制限しない一般の **大定理の予想** を発見・確定することを目的とする。

**解法に用いる数学的枠組みは事前に固定しない。** Beck–Chevalley `mate` の可逆性、高次冪等完備化、比較類 $H^2(T, k)$、有限群表の 4 群直積同型 `(N11)`、経路複体のホモロジーはいずれも有力な候補であるが、検証と反証の過程で複数領域を統一的に説明できる別の不変量や構造が得られれば、それを採用してよい。

## 2. 出発点となる 3 つの設定と既知の乖離例

次の 3 つの異なる設定において、局所的または 1-切断（対象・可否・最小費用）の水準では整合しているにもかかわらず、比較の合成・細分・大域貼り合わせの水準で破綻または複雑性増大が生じる具体例を出発点とする。

### 設定 A：抽象化・部分商に沿う合流の持ち上げと、比較合成を支える核の複雑性下界（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md)・[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §5.3・数学本文第 8–16 章）

- **局所観測と大域挙動の乖離 1（合流の整合選択と決定不能性）**: 2 項部分操作において各合流は単独では実装でき正確な商を与えるにもかかわらず、全合流に共通する保存切断が存在しない反例がある（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) 冒頭）。また自由圏の内部分割矢が無向閉路を含むと、局所化が余分な $H^1 \cong \mathbb{Z}$ を生み 1-圏商と一致しない（[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) §5.3 定理 5.3a）。さらに可視群と全射が自由な比較表からの逆実現判定は、高さ 2・各段 1 点・1 ビット（$|\mathrm{Hom}(i, j)| \le 8$）でも決定不能である一方（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) §60.95 `(290fj)`）、整合解を 1 組与えれば入力長の多項式時間で判定可能となる（同 §60.42 `(290bl)`）。
- **局所観測と大域挙動の乖離 2（2-射合成の強制する核の増大）**: 有限半順序 $T$ と比較類 $u \in H^2(T, \mathbb{F}_2)$ に対し、任意回の重心細分と自由な可視群・全射を許した最小核位数 $F_\infty(a)$ は、6 次元で可視群同型限定の 128 から全射許容の 32（$1/4$）へ低下したのち 7 次元で再び 128 へ戻り（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) §61.31・§61.56）、多項式上界は反証済みで $\Omega(\sqrt{a}) \le \log_2 F_\infty(a) \le 2\lfloor a/2\rfloor + 1$ が成り立つ（同 §61.29 `(303ae)`）。また 2 ビット自己同型では、1 ビット時の定数上界 8（同 §60.69）と対照的に、最小核指数も多項式非有界となる（同 §§60.111–60.112 `(290gf)`・§63.2）。
- **未解決課題**: [n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) では、重心細分不変な最小核ビット数の線形下界 $\log_2 F_\infty(a) \ge ca$（§63.1 第一候補）、2 ビット自己同型での最小核指数の計算可能上界 $2^{b(N)}$（§63.2 第二候補）、奇素数合流状態数比 $d_{\mathrm{all}}(H; p) = p(d_{\mathrm{fail}}(H; p) - 1) + 1$（§63.4 第四候補）、および 2 色平面二分木において生成 Beck–Chevalley `mate` の同型性を判定するための葉数上限 `P033`（§63.5 第五候補、[第 15 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md) 問題 15.11）が残されている。あわせて数学本文では、非可換核・非可逆 view 変更・商スタック上の診断降下を含む解族と比較射の持ち上げ判定が未解決である（[第 8 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) 問題 8.19、[第 9 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) 問題 9.17・9.18、[第 11 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) 問題 11.19、[第 12 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md) 問題 12.12、[第 14 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) 問題 14.12、[第 15 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md) 問題 15.10、[第 16 章](../../docs/aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 問題 16.19）。

### 設定 B：非同期移行における比較群つき貼り合わせと高次反復試験の限界（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md)・[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md)）

- **局所観測と大域挙動の乖離**: 3 部品直列移行において、左右の担当がそれぞれ局所パレート前線だけを残すと全体で容量 1 で実行可能な移行経路が消滅する（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) 冒頭・§5 `D2`）。さらに値に不可欠な位置だけを残すと同点最適解と自己同型群が失われ（同 §12.11 `Q13`）、深さ $b$ の 2 個体合流では同型類と固定代表自己同型が 1 段で確定しても全比較の回復には最小 $2b$ 段が要る（同 §6.9.4 `W31`）。特に Thue–Morse 列の接頭辞を用いた構成 `N12`（同 §18.7）では、費用・ピーク・可否・同型類数・自己同型位数がすべて一致し任意の 1 箇所反復試験 `(N3)` の階数が 4 以下に留まるのに、群の積構造の違いにより全体行列が無限階数となり、全 $b$ での有限試験可能性判定は $\Sigma^0_2$ 完全となる（同 §18.8 `N13`）。
- **未解決課題**: 共有群 $C_p$ の 1 回の直列接続において、任意の 6 語（$u, v, w, p, q, r$）を固定した 1 箇所反復 `(N3)` の有限階数性から 4 群直積同型 `(N11)`（$G_{xy} \times G_{x'y'} \simeq G_{xy'} \times G_{x'y}$）を満たす正則有限分割が導かれるかが未解決である（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §18.11 候補 Ⅱ 修正版；最小標的は §18.11.5 の $p = 2,\ [G, G] \subseteq Z(G),\ g^4 = 1$ で中心商が交換子直交 2 成分に分かれる系）。あわせて、一般の無限候補や長さ無制限の局所データからの最適経路 groupoid 再構成も残されている（[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 問題 E.1）。

### 設定 C：多資源許容表・再生資源・高次経路空間における退路維持と行き詰まり解消（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §11.8・§14・[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.5）

- **局所観測と大域挙動の乖離**: 1 資源の非同期移行は長さ 3 以下の相手への応答だけで完全決定できるのに対し（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §12.2 `D5`）、3 色の固定許容表に終端全解放 1 文字を加えるだけで有限試験判定が $\Sigma^0_2$ 完全となり、行数 $\le 2$ でも十分な試験の最大語長に計算可能な一様上界が存在しない（同 §14.4 `T4, T5`）。さらに禁止小表 `(16)`（近傍直積内の誘導 8 頂点道または長さ 6 以上の誘導閉路；同 §14.5 `T6`）を避けても、中心から長さ $3, 2, 2$ の 3 枝を持つ木と両側の解放文字だけで $\Sigma^0_2$ 完全が生じる（同 §14.7 `T8`）。また再生資源系では、静的検証と最小費用修復を通過した上位候補すべてが 4 手でサイフォン枯渇・全停止を起こし（[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.5 定理 5.2）、触媒総増減 $\Delta C = 0$ の反応でも動的実行には触媒数 $k^* = 3$ が必要となる（同 定理 5.1）。
- **未解決課題**: 分岐を持ちつつ 3 枝木 `T8` も禁止小表 `(16)`（誘導 8 頂点道または長さ 6 以上の誘導閉路）も含まない中間多資源許容表について、判定可能と $\Sigma^0_2$ 完全の完全二分法を求めることが未解決である（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §14.5–§14.8）。あわせて、幅 1 経路複体 $X_b$ の高次ホモロジー消滅容量比 **`R13`**（同 §11.8 式 `(R9)`：$\widetilde{H}_k(X_b; \mathbb{F}_2) \to \widetilde{H}_k(X_{\lfloor(1 + 1/\lceil(k+1)/2\rceil)b\rfloor}; \mathbb{F}_2)$ が零写像か）、および一時資源・再生資源上限と常時退路を保つための必要予備資源と局所保持データの決定が残されている。

## 3. 既解決の範囲と既存理論との差別化

以下は前提（既知）とし、再証明や言い換えの対象にしない。

- **既存のグラフ理論・モデル検査・1-圏論の言い換え**: 通常の最短経路探索、無向カット幅・木幅、単なる 1-圏の極限・余極限や古典的ファイブレーションの用語置換は新規性なしとみなす（[n1025](../../docs/note/n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) §2.5 定理 5.1 のとおり、無向カット幅計算と有向順序制約のあいだには実測の分離ギャップが確認済みである）。
- **既解決の特殊範囲**: 第 6 問側では、単項部分操作の商と保存切断（[第 9 章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) §9.6）、可換核・固定表示での群切断方程式（同 §9.7）、可視群・全射固定時の逆実現判定（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) §58）、および 1 ビット自己同型の最小核指数上界 8（同 §60.69）を出発点の既知事実とする。第 8 問側では、1 資源非同期移行の完全決定（長さ 3 試験、非適応 $b(b+3)$ 問、適応 $2b+1$ 問：[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §12 `D5–D8`）、2 種類資源および 3 種類 1 本限定の許容表判定（同 §13–§14 `S5–S7`）、道の直和許容表での 7 頂点対 8 頂点二分法（同 §14.8 `T9–T11`）、および有限時間列付き局所木分解からの最適経路 groupoid 再構成（[付録 E](../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 定理 E.6）を既知事実とする。
- **特殊例への制限の禁止**: 1 資源のみ、可換核のみ、1-切断（対象・可否・最小費用のみ）への限定、可視群・全射の固定のみ、無分岐許容表のみ、固定長の移行手順のみに制限せず、**2-射・比較（自己同型・再同定）の合成、非可換核または多ビット自己同型、複数資源・再生資源制約、任意長・細分可能な経路および構造**の一般性を保つ。

## 4. 初期の対立仮説（検算前に判別入力を定める出発点）

単一の仮説に固定せず、次の 3 つの対立仮説を比較し、D1 で予測が分かれる判別入力を定めてから検証を始める。

- **仮説 H1（細分・貼り合わせ不変な高次障害による統一説）**: 設定 A（抽象化・部分商に沿う合流と比較合成の核下界）、設定 B（比較群つき非同期移行の貼り合わせ・有限階数判定）、設定 C（多資源・高次経路空間での退路維持と予備資源比）を共通に支配する細分不変・貼り合わせ不変な高次障害または不変量が存在し、それにより持ち上げ可能性・核複雑性の下界・貼り合わせに保存すべき最小比較データ・必要予備資源比が統一的に決定される。
- **仮説 H2（直交成分・臨界分類説）**: 静的構造上の比較合成の核下界（設定 A）と、動的移行における比較群・多資源の貼り合わせおよび計算可能性転移（設定 B・C）は独立した成分に分かれるか、あるいは自己同型ビット数・群の交換子構造・許容表の分岐構造・経路複体次元 $k$ に関して鋭い臨界条件（判定可能対 $\Sigma^0_2$ 完全、多項式対指数、消滅容量比）を持ち、新しい不変量で分類できる。
- **仮説 H3（普遍的下界・有限要約不可能性説）**: 局所最適値・有限反復試験・1-切断のみから大域の整合的な持ち上げや移行経路貼り合わせを保証する有限な要約は一般には存在せず、抽象化で忘れる自由度・比較の 2-射構造・多資源の同時制約・必要な核規模または予備資源のあいだに普遍的な不可能性または下界関係が成り立つ。

## 5. 達成条件と横断チェック対象

- **共通達成条件**: [conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) の「大定理の予想」認定の 7 条件すべてを満たし、独立 3 レーン査読すべてで `No major findings` を得ること（逆向きの証明・線形化・未証明箇所の 1 点集約は必須とせず、アブレーションで直交性を確認した 2 成分型も許容する）。
- **固有の達成要件（以下をすべて満たすこと）**:
  1. **一般性の保持（特殊例への制限の禁止）**: 予想の主張は、1 資源のみ・可換核のみ・1-切断（可否や最小費用のみ）・可視群固定のみ・無分岐許容表のみといった狭い設定に制限せず、2-射（比較・再同定）の合成、非可換核または多ビット自己同型、複数資源・退路制約、任意長または細分を含む AAT の語彙（Atom、Law、実現、変更、観測、抽象化）で自然に記述されていること。
  2. **複数領域の未解決課題への実質的適用（一方向埋め込みの禁止）**: 設定 A（[n1038](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) 第一・第二・第四・第五候補や非可換核・`mate` 持ち上げ）、設定 B（[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) 候補 Ⅱ 修正版や長さ無制限の最適経路 groupoid 再構成）、設定 C（分岐付き多資源許容表の二分法・`R13` 高次経路消滅容量比・再生資源の退路条件）のうち、**少なくとも 2 つの設定の既存の未解決課題**（単一予想による統一を主張する場合は第 6 問〔設定 A〕と第 8 問〔設定 B または C〕を横断すること）が、確定する予想（またはアブレーションで直交性を確認した対）によって具体的に前進すること。ある特殊問題を別設定に埋め込んで再現しただけでは完了とみなさない。
  3. **ソフトウェア工学への実質的影響**: ① 仕様駆動開発（抽象仕様の更新から詳細実装への反映）において、複数変更の合流と再同定まで保って持ち上げ可能かを仕様段階で検査し、中間層を細分しても消えない最小実装規模を見積もる基準、および ② 複数サービスにまたがる段階移行において、各部分の局所最適切り捨てによって全体の実行可能ルート・常時退路・再生資源を失わないために残すべき経路・比較データと必要予備資源を決める基準が、固定した費用・判定規則のもとで予想から具体的に導けること。
- **横断チェック対象**: [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の第 3 問（[G-146](G-146-aat-degenerate-separation-and-finite-word-bounds.md)：ガード付き操作の決定可能性と準アフィン生存領域での $\mathrm{AG}\,\mathrm{EF}$ 判定との役割分担）、第 4 問（[G-144](G-144-aat-change-containment-and-structural-decoupling.md) の並列統合容量・中間抽象）、第 10 問（動く語彙・非簡約商での比較降下：[n1039](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §17 候補 Ⅰ）、および [G-143](G-143-aat-future-equivalence-and-preemptive-choice.md)（[レポート](../reports/G-143-aat-future-equivalence-and-preemptive-choice.md) §§30–31 の合流先における比較回復・一ビット復号との関連）。
