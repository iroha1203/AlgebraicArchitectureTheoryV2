# n1040: AAT・SHIGUREが解くべき10の問題

> **ソフトウェア工学が長年抱えてきた根本問題を、意味の空間の幾何として定式化し、証明可能かつ計算可能にする。**
>
> **現在の構造と許容される変更から、到達可能な未来の構造をどこまで決定できるか。**

本ノートは、[GitHub Discussion #8563（AAT・SHIGUREが解くべき10の問題の策定と、その意図）](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/discussions/8563) での議論を整理し、2027年以降の AAT・SHIGURE 研究の軸となる 10 の大問題と、それらを横断する統一構想をまとめたものである。

研究の方向性は [研究の全体目標](../research_goal.md) に従う。選定にあたっては、SHIGURE v2 構想の起点である [n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) から [n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) までの研究ノート群（全17本）と、[代数幾何的 AAT 数学本文](../aat/algebraic_geometric_theory/README.md)（全24章・付録A–E、明示的な問題全22問）の到達範囲・反例・未解決問題を横断して精査した。

---

## 1. 研究の位置づけと策定の意図

### 1.1 ソフトウェア工学と AI 駆動開発における位置づけ

本プログラムは、ソフトウェア工学の根本問題を数学的に定式化することを研究の目標に置き、AI 駆動開発を、今日その必要性が最も鮮明に現れる応用領域として位置づける。

| 観点 | 位置づけ |
| --- | --- |
| 数学的な研究対象 | ソフトウェアの意味の空間と、その中での進化 |
| 解決を目指す学問上の課題 | ソフトウェア工学が長年抱えてきた根本問題 |
| 現代における最重要の応用領域 | AI 駆動開発 |

仕様と実装の整合、独立開発の統合、技術的負債による硬直化、稼働中システムの段階的移行はいずれも、開発主体や手法が変わっても残る問いである。AI エージェントが短時間に多数の変更案を生成し並列に適用する時代には、人間の読解や事後のテストだけでは「将来の選択肢を残す案」を見分けきれなくなり、これらの根本問題を決定論的に計算する必要性が一層高まっている。

### 1.2 出発点となった 3 つの反例

直近の研究ノートには、問題群の出発点となる 3 つの反例がある。

- **[n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md)**：公開値について消える多項式を全次数で調べても区別できない 2 つの実装が、同じ仕様変更を加えると、片方だけ値を動かせる。
- **[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md)**：仕様上の合流を一つずつ実装できても、すべての合流で同じ仕様状態に同じ実装状態を割り当てることができない。
- **[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md)**：左右の担当がそれぞれ最も安い移行案だけを残すと、予備の接続が 1 本でも実行できる全体の移行案が消える。

観測をそろえる、仕様にまとめる、候補を絞る。どの段階でも、後で必要になる区別を失いうる。これらの現象をどこまで同じ数学で説明できるかが、10問全体の中心にある。

### 1.3 策定の方針と二段構造

- **解法に使う数学を先に固定しない**：個々の問題を独立に攻略し、その過程で繰り返し現れる不変量・障害・反例から SHIGURE の統一構造を見いだす。統一原理の候補は、別の問題で新しい定理や反例を導けるかで評価する。2 つの問題が同値だと分かれば、問題数が減ること自体が成果になる。
- **各問を二段構造で定める**：
  1. **上段（普遍の問いと工学への帰結）**：特定の数学的道具（コホモロジー、導来余接、スタック、行列階数など）を固定せず、AAT 本来の語彙（Atom、Law、実現、変更、観測、抽象化）だけで問いを立て、それがソフトウェア工学と AI 駆動開発のどの課題を解くかを明記する。
  2. **下段（前提・反例・最初の試金石）**：既解決の範囲、基底環や試験代数の切り分け、決定不能領域を明記したうえで、現在 SHIGURE で見えている具体的な未解決命題を最初の試金石として紐づける。
- **反例と不可能性も解決に含める**：分類定理や構成法に加え、要求を満たす方法が存在しないことの証明も解決に含める。反例が出たときは、原問題を否定したのか、候補にした解法だけを退けたのかを区別する。
- **10 という数は目安とする**：研究の進展に応じて統合や入れ替えを行い、問題群の外から新しい問いが生まれる余地も残す。

### 1.4 対象とした既存ノート群（`n1023`〜`n1039`）

| 区分 | ノート | 主な内容 |
| --- | --- | --- |
| 構想と実測 | [n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md)・[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)・[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)・[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md) | SHIGURE v2 / ArchSig v0.7.0 の構想、ArchSig v0.6.0 による OSS 実測・異分野実験・技術的負債の第一原理実測と自己解剖 |
| 数学基礎 | [n1027](n1027_shigure_v2_mathematical_foundations.md) | 高次トポス・算術導来代数幾何による修復・進化・開閉双対の枠組み |
| 不可逆性の解析 | [n1028](n1028_irreversible_repair_capacity.md)・[n1029](n1029_locality_of_irreversible_change.md)・[n1030](n1030_the_cost_of_irreversible_integration.md)・[n1031](n1031_irreversible_change_and_distributed_detection.md) | 不可逆な修復・変更の情報量、局所性と有限試験、統合の限界、分散検出との双対性 |
| 広域探索 | [n1032](n1032_exchange_invariants_and_the_geometry_of_repair.md)・[n1033](n1033_composition_information_and_the_dynamics_of_repair.md)・[n1034](n1034_universal_limits_of_observation_and_change.md) | 交換不変量・修復の幾何、合成情報と修復の力学、観測と変更の普遍的限界 |
| 個別深掘り・反例 | [n1035](n1035_effective_radii_and_asymptotic_matrix_ranks.md)・[n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md)・[n1037](n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md)・[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md)・[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) | 試験場所・半径・並列本数、非線形最小実現と Law 発見、一様語長と冪零試験点、非可逆翻訳の持ち上げと逆問題、非同期移行の最適経路と貼り合わせ |

---

## 2. 10 の大問題（一覧）

| # | 問題 | AAT の問い | ソフトウェア工学への帰結 |
| --- | --- | --- | --- |
| **1** | **未来同値と有限整合の大域化** | 許容される変更への応答が一致することから、元の実現と実現間の変換はどこまで決まるか。どの有限段階の変更試験も満たせる仕様が、全段階を通じた一つの実現を持つのはいつか。 | 現在のテストには通るが将来の仕様変更で行き詰まる設計を実装前に見分け、短期改修の積み重ねが長期的に破綻しないかを保証できる。 |
| **2** | **最小観測と秘密保存診断** | 限られた観測と介入から偶然の一致を排して真の Law と修復を特定するには、最小で何を試せばよいか。逆に、公開診断をいくつ集めても内部の秘密を漏らさず違反原因だけを特定できるのはいつか。 | 仕様書のない既存コードから最小の読解と検証で真の設計法則を逆算でき、組織間で機密を伏せたまま結合障害の原因を特定できる。 |
| **3** | **見かけの適合の分離と変更列の有限決定** | 具体的な値の上では正しく振る舞う退化実現と、意図された健全な冗長構造を何で分けられるか。何手先までの変更列が安全で退路を保てば、その先も永久に安全と言えるか。 | 正当な多層防御を壊さずに退化実装や休眠バグを遮断し、長期運用における無破綻とデッドロック不在を有限の検査で証明できる。 |
| **4** | **変更波及の封じ込めと並列統合容量** | 一箇所の変更が周囲に留まり全域へ波及しない条件と、部品単体の有限試験からあらゆる接続先での交換を保証できる条件は何か。全体を見ない独立変更を、同時にどこまで統合できるか。 | システム全体を読まずに並列開発・部品交換を行っても、変更波及や統合時の衝突連鎖を起こさないモジュール接点を設計できる。 |
| **5** | **局所検査からの大域最小コスト近似** | 全体を一度に扱えない大きな実現族において、限られた範囲の局所検査と有限件の同時試行だけから、全域での一件あたり最小実装・修復コストを任意の精度で求められるか。 | 全体を一度に解析できない大規模システムでも、変更周辺の局所読解と少数のシナリオ検証だけで大域の最小変更コストを精度保証付きで算出できる。 |
| **6** | **抽象化に沿う変更の持ち上げと複雑性の下界** | 詳細を忘れた抽象モデル上の変更を、変更の合成や合流まで保ったまま具体実現へ一貫して持ち上げられるのはいつか。中間層を何度細かく分けても消せない具体実現の最小規模を何が決めるか。 | 仕様の更新を詳細実装へ一貫して反映できる条件を定め、いくら抽象層やサービスを細かく分けても消えない本質的な複雑性の下限を見極められる。 |
| **7** | **先読みなしの選択・硬直化と新抽象の逆算** | 次の要求を知らないまま不可逆な変更を重ねるとき、将来の選択肢を失わない最小の備えは何か。毎回の最小コスト変更がなぜ硬直化を生み、外部の意味を保ってそれを解消する最適な中間抽象を逆算できるか。 | 将来の変更余地を狭める修正を見分けて技術的負債の蓄積を予測し、外部の振る舞いを保ちながら変更の自由度を回復する中間抽象を導ける。 |
| **8** | **資源と退路を守る移行経路の貼り合わせ** | 一時資源の上限と常時引き返せる退路を守りながら、相手の手順が決まる前に各部分で何を残せば、個体の対応まで整合する全体の最適移行経路を組み立てられるか。どれだけの予備資源で行き詰まりが消えるか。 | 部門ごとの局所最適で全体の移行ルートが消える事故や途中の資源枯渇を防ぎ、稼働中システムを止めずに刷新する安全な段階的移行計画を構成できる。 |
| **9** | **連続・局所緩和と離散整数実現のギャップ** | 実数への緩和でも、あらゆる素数冪でのモジュラ検査でも解ける Law と修復が、整数の実現ではなぜ破綻するのか。何件をまとめて処理し、何ビットの精度を持てば、整数でも無駄なく実現できるか。 | 連続近似や単体テストを通過した設計が、金額精算・固定精度演算・離散資源割当の実運用で大域破綻するバグを根絶し、最適な処理単位と必要ビット幅を算出できる。 |
| **10** | **動く語彙・担体と自己更新する検証の安定性** | Atom の分裂・合流や Law・語彙自体の変化をまたいで、有限の履歴から個体と変更の同一性をいつ復元でき、異なる語彙の二体系を結ぶ最小の共通拡張はどう作れるか。検証規則自身が次世代の検証を承認する系は、いつ暴走や突然の崩壊を免れるか。 | 概念やルールが変容し検証体制自体も世代交代する長期開発において、版をまたぐ意味の追跡、異種システム間の最小ブリッジ構成、崩壊しないガバナンスを実現できる。 |

---

## 3. 10問を横断する構想：未来から現在を復元できるか

SFT は今後、AAT の内部に全面的に取り込む。SFT で追ってきた「開発の営みが、到達可能な未来をどう変えるか」という問いを、AAT の内部で逆向きにも捉えることが、10問を貫く統一原理の候補となる。

> **あるアーキテクチャが許す変更と、その先に残る選択肢を知れば、元のアーキテクチャをどこまで復元できるか。**

### 3.1 制限米田関手 $\Phi$ と 3 つの柱

設計とその間の射からなる圏を $\mathcal{C}$、許容される変更要求・介入・接続相手を試験として組織した圏を $\mathcal{T}$ とする。設計 $X$ に対し、試験 $T$ への応答を $\Phi_X(T)$ と書き、次の関手を考える。

$$
\Phi \colon \mathcal{C} \longrightarrow \operatorname{Fun}(\mathcal{T}^{\mathrm{op}}, \mathcal{S})
$$

ここで $\mathcal{S}$ は応答の空間の圏であり、可否や最小費用だけでなく、変更経路や経路間の比較も保持できるようにする。全対象からの写像空間をそのまま応答に取れば通常の米田の補題が使えるが、研究課題は**実際に許される変更要求から作った試験族 $\mathcal{T}$ だけでどこまで復元できるか**を明らかにすることにある。目標の一つは、自然な写像

$$
\operatorname{Map}_{\mathcal{C}}(X, Y) \longrightarrow \operatorname{Map}_{\operatorname{Fun}(\mathcal{T}^{\mathrm{op}}, \mathcal{S})}(\Phi_X, \Phi_Y)
$$

が同値になる条件（充満忠実性）を求めることである。ただし、10問全体の共通の座標系として機能させるには、次の 3 点を同格に扱う必要がある。

1. **充満忠実性だけでなく、ファイバーと像も同格の柱に置く**：現実的な試験族 $\mathcal{T}$ では充満忠実にならないことが多い（[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md)、[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md)）。「同じ応答を返す設計の差（ファイバー：第1・2問）」「どのような応答の表が一つの実在設計から生じるか（像と降下条件：第4・6問）」「応答間の自然変換から設計間の射を復元できるか（充満性：第6・8問）」を分けて追う。
2. **値域 $\mathcal{S}$ の拡張余地を残す**：$\mathcal{S}$（$\infty$-亜群）では比較が可逆になるため、不可逆な向き（第4・7問）や定量的な費用・一時資源（第5・8問）を扱う際は、向き付き（$\mathcal{C}\mathrm{at}_\infty$）や費用・重みで豊穣化した前層まで射程に入れる。
3. **$\mathcal{C}$ の射の種別と、定量的稠密性・圏の変化を切り分ける**：$\mathcal{C}$ の射が「変更・移行」なのか「翻訳・抽象化」なのかを具体例上で固定する。また、稠密性の定量的・計算可能版（第3・5問）や、$(\mathcal{C}, \mathcal{T})$ 自体が変化する族（第10問）は別の層として明示する。

### 3.2 「いつ選ぶか」の先行例（二段階モデルの小命題）

応答に何を残すべきかは、先読みなしの選択を考えると鮮明になる。今日、2 つの移行案から 1 つを選び、明日、要求 $a, b, c$ のどれか 1 つが届くとする。今日の決定は覆せず、成功する経路の費用はすべて同じとする。

| 設計 | 案 1 を選んだ後に対応できる要求 | 案 2 を選んだ後に対応できる要求 |
| --- | --- | --- |
| $X$ | $a, c$ | $b, c$ |
| $Y$ | $a, b, c$ | $c$ |

$a, b, c$ に応じられる案は、両設計とも順に 1 個、1 個、2 個である。要求別の可否、最小費用、成功する案の数まで一致する。それでも、明日の要求が分かる前に、どれが来てもよいように選べるのは $Y$ の案 1 だけである。**要求ごとに成功する経路があること（$\forall\text{要求}\,\exists\text{経路}$）と、先読みせずに全要求に応じられる方策があること（$\exists\text{事前選択}\,\forall\text{要求}$）は異なる。**

この二段階モデルで、明日の要求が $d \ge 1$ 種類、今日の案が既知の $m \ge 1$ 個（案 $i$ が扱える要求集合を $B_i \subseteq D$）あり、1 つの試験 $S \subseteq D$ で「どの $s \in S$ が届いても対応できる今日の案があるか（可否 $P(S) = [C(S) > 0]$）」または「何個あるか（個数 $C(S) = \#\{i \mid S \subseteq B_i\}$）」を聞くとする。全要求に備えられるかを必ず判定するために、1 つの試験で束ねる要求数の上限 $k$ の最小値には次の差が生じる（紙上の証明と $d=1,\dots,4,\ m=1,\dots,6$ の計 77,850 設計の列挙で検算済み；Lean 形式化および文献上の新規性確認は未実施）。

| 試験の返答 | 一度に束ねる要求数の上限 $k$ の最小値 | 要求 8 種類・初手 8 案の場合 |
| --- | --- | --- |
| 可否 $P(S)$ | $\min(d, m)$ | 8 種類 |
| 個数 $C(S)$ | $\min(d, 1 + \lfloor\log_2 m\rfloor)$ | 4 種類 |

- **可否の場合**：$P(S)$ が偽なら各案 $i$ ごとに扱えない要求 $s_i \in S$ を 1 つずつ選べば高々 $m$ 件で全案が落ちる。逆に $r = \min(d, m)$ 個の印を付け、$X$ では各印だけを外した案を並べ、$Y$ では全要求を扱える案を並べると、$r$ 未満の試験では区別できない。
- **個数の場合**：個数が異なる最小サイズの試験 $S$（$r = |S|$）に対し包除原理を適用すると、$B_i \cap S = T$ となる案数の差が正になる $T \subseteq S$ が $2^{r-1}$ 個生じるため $2^{r-1} \le m$。逆に $r = \min(d, 1 + \lfloor\log_2 m\rfloor)$ 個の印の偶数・奇数部分集合を $X, Y$ の案に取ると、$r$ 未満の試験では区別できない。

さらに三段階にすると、どの段の案を数えるかが効く（初手 1 案、二手目 4 案、最後の要求 4 種類の例では、3 種類以下の試験で延長できる初手の数は常に 1 だが、二手目の案の数を聞けば 1 種類の試験でも区別できる）。このように、観測の束ね方（第2問）と先読みなしの選択（第7問）は、$\Phi$ の応答設計を通じて直接結びつく。

---

## 4. 各問の二段定義

以下、10 の大問題それぞれについて、上段（普遍の問い・ソフトウェア工学と AI 駆動開発への帰結）と下段（前提・反例・既解決との切り分け・SHIGURE での最初の試金石）を定める。

### 第 1 問　未来同値と有限整合の大域化

> **許容される変更への応答が一致することから、元の実現と実現間の変換はどこまで決まるか。どの有限段階の変更試験も満たせる仕様が、全段階を通じた一つの実現を持つのはいつか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  現在の仕様を満たすだけのテストでは、将来の変更に耐えられる設計と、数回の改修で行き詰まる設計を見分けられない。本定理が成り立てば、変更を先に課す最小の試験から設計どうしの将来の変更余地を比較でき、短期の改修を整合的に積み重ねても長期的な単一システムにまとまらなくなる仕様欠陥を早期に検出できる。AI 駆動開発では、現在のテストにすべて合格した複数の AI 生成設計案から、将来の仕様変更で詰まない案を実装前に機械的に選別できるようになる。
- **前提・反例・既解決との切り分け**：
  [n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) の $(x, x+y^2)$ 対 $(x, x(1+y))$ は、現在消える多項式が全次数で一致するのに変更 $q = p^2$ の下で 2 次から自由度が分かれる。制限米田関手 $\Phi$ による形式核復元 `(16.2)` は有限体・$\mathbb{C}$ 上で成り立つ一方、全有限段整合 $L(P)$ から大域解 $C_\infty(P)$ が出ない現象は $\mathbb{C}$ 上では消えるため、可算体 $k = \overline{\mathbb{Q}}$ 上で定式化する。また、一様打切りを持たないが大域解に収束する分類Ⅱと、大域統合不能な分類Ⅲを区別する。
- **SHIGURE での最初の試金石**：
  [n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) **北極星 Ⅱ `(20.2)`**（$L(P) \land \neg C_\infty(P)$ を持つ公開図の $\Sigma^1_1$ 普遍性；最小標的は平面の平行 2 射 $(x,z), (2x,z)$ と星形分類Ⅱの停止判定 §16.22）、独立平方零試験からの単項式環復元 `O14`（[n1034](n1034_universal_limits_of_observation_and_change.md) §12.6）、および制限断片・診断複体 $D_q$ からの再同定（2-射）回復と非可算図式の高次 $R^p\lim$（[第3章](../aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md) 問題3.9、[第13章](../aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md) 問題13.10、[第16章](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 問題16.18、[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) O1–O11）。
- **$\Phi$ での位置**：$\Phi$ のファイバー（核）と有限段逆極限の差。

---

### 第 2 問　最小観測と秘密保存診断

> **限られた観測と介入から偶然の一致を排して真の Law と修復を特定するには、最小で何を試せばよいか。逆に、公開診断をいくつ集めても内部の秘密を漏らさず違反原因だけを特定できるのはいつか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  仕様書のない既存システムや複数組織にまたがる連携基盤では、観測不足による偽の法則の誤認と、診断情報の突合による意図しない機密漏洩の両方が起きる。本定理が成り立てば、最小の観測と介入で真の設計法則と具体的な修復解を特定する手順と、内部構造を秘匿したまま結合違反の原因だけを返す診断条件が決まる。AI 駆動開発では、`ArchSig` が「次にコードのどこを 1 箇所読み、どのプローブを 1 本打てば Law と修復解が確定するか」を計算して LLM の読解を誘導し、過学習による偽の仕様抽出を防げる。
- **前提・反例・既解決との切り分け**：
  閉じた周回記録を全周期集めても基準点の特異点（$uv - w^2 = 0$ 対 $1$）は戻らないため、開いた移送記録と基準点変更試験が必要となる（[n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) §18.8）。また個別には漏洩ゼロの出力マスク 2 つの突合で秘密が漏れる（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md) Exp 2）。なお線形・導来系の**修復存在判定**の質問数 $m_{\mathrm{dec}}$ は [n1027](n1027_shigure_v2_mathematical_foundations.md) 定理2.5–2.7 で解決済みであり、未解決の核は**具体的修復解・全解 groupoid・正則切断の出力質問数**にある。
- **SHIGURE での最初の試金石**：
  [n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) **北極星 Ⅰ `(20.1)`**（まず $\mathrm{SL}_2$ 漸化式 `(19.1)` の一次偽陽性上界 $\deg\gcd(x^{2^n} - x, R) \le C \cdot 2^{n/2}$）と単一操作計算可能性 `K2, K3`、古典 Hankel 階数が発散するトロピカル・閾値混合系の有限語決定（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md) Exp 6）、[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) **第三候補 `(304)`**（線形検査数・正の検出率を保つ $\mathbb{F}_2$ 対称双線形診断の最小階数 $r_* = 3$ か）、[第20章](../aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md) 問題20.12・[第21章](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md) 問題21.10、および秘密保存核 $\check{H}^1(\mathscr{N}_\ell)$ の定量的漏洩不等式（[n1027](n1027_shigure_v2_mathematical_foundations.md) §4.3）。
- **$\Phi$ での位置**：試験圏 $\mathcal{T}$ の最小生成、標本複雑度、および公開像からの情報漏洩限界。

---

### 第 3 問　見かけの適合の分離と変更列の有限決定

> **具体的な値の上では正しく振る舞う退化実現と、意図された健全な冗長構造を何で分けられるか。何手先までの変更列が安全で退路を保てば、その先も永久に安全と言えるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  テストを通すことだけを目標にした修正では、特定入力だけで成り立つモック退化、例外の握り潰し、他変更との合成で初めて顕在化する休眠バグが混入する一方、冗長な制約を一律に禁じると複式簿記のような多層防御まで損なわれる。本定理が成り立てば、退化実装と健全な冗長構造を分離し、任意長の運用列に対する安全性と退路維持を有限手の検査で判定できる。AI 駆動開発では、自律エージェントによる報酬ハッキングを有限時間の CI で確実に遮断しつつ多層防御を保護できる。
- **前提・反例・既解決との切り分け**：
  ゼロ乗算モック $tz = 0$ は古典 Kähler 微分の $\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y)) = 0$ すら騙し（[n1027](n1027_shigure_v2_mathematical_foundations.md) 命題4.5）、2 分割 PR の休眠配線は具体点の全無限語実行を通過する（[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) 定理1.3）。また [n1037](n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) のアフィン一次系では体係数・可換 $\mathbb{Q}$-代数上の $N^2$ 上界は解決済みで、**予想 A** の核は**小素数（$p \le N^2 + 1$）の冪零係数ねじれを持つ普遍環 $\mathbb{Z}[a,b,x]$** にある。非線形（$d \ge 2$）では体係数のまま幾何点の語長上限と冪零試験点の語長上限が分離する。
- **SHIGURE での最初の試金石**：
  導来余接 $H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})$・二次精錬 $Q_\omega$・高次 Kuranishi 障害（$\nu \ge 3$）による退化と多層防御の層別化（[n1027](n1027_shigure_v2_mathematical_foundations.md) §§4.4–4.6）、[n1037](n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) **予想 A**（$B_{\mathrm{univ}}(N, m, 1, 1) \le N^2$、まず $N = 4,\ p \le 17$）・**予想 Q**（$B_{\mathrm{univ}}(N, m, 2, 1) \le E_{CN}$）・標数 0 の 3 変数 2 操作における幾何点語長（多項式か）と二重数語長（$d^{(1/2+o(1))d}$ 爆発）の分離、および準アフィン生存領域上の $\mathrm{AG}\,\mathrm{EF}$ とガード付き精錬の停止条件（[第24章](../aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) 問題24.8、[n1027](n1027_shigure_v2_mathematical_foundations.md) 問題6.5 後半）。
- **$\Phi$ での位置**：試験長・試験代数（点か冪零ジェットか）の明示的有限上界。

---

### 第 4 問　変更波及の封じ込めと並列統合容量

> **一箇所の変更が周囲に留まり全域へ波及しない条件と、部品単体の有限試験からあらゆる接続先での交換を保証できる条件は何か。全体を見ない独立変更を、同時にどこまで統合できるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  複数チームが同じシステムを並列に変更すると、1 箇所の編集が遠隔モジュールへ波及し、個別テストが通った変更どうしが統合時に意味的衝突とリバート連鎖を起こす。本定理が成り立てば、モジュール分割と組織構造の限界（Conway の法則）が厳密な容量定理となり、未変更領域を走査せずに部品交換と並列統合を成立させる接点（セパレータ）を設計できる。AI 駆動開発では、多数の AI エージェントがモノレポ全体を読まずに並列変更しても衝突連鎖を起こさず連続統合できる上限と接点条件が決まる。
- **前提・反例・既解決との切り分け**：
  必要記憶 0 ビット・常時可解な系でも係数 $a = 2$（有界封じ込め）と $a = 3$（速度 1 で全域波及）に分かれる（[n1029](n1029_locality_of_irreversible_change.md) `(90)`）。共有型に **3 値型が 1 つ入った瞬間に接続前の極小矛盾表 $\mathfrak{C}_b$ が破綻**し（[n1031](n1031_irreversible_change_and_distributed_detection.md) §6）、局所制約を 1 行緩めると他部門の必要状態が爆発する非単調制約逆説も生じる（同 §9）。
- **SHIGURE での最初の試金石**：
  [n1029](n1029_locality_of_irreversible_change.md) `(101)` の破綻を避けられる非線形な相対修復の特徴付けと非可換移動上の成長分類（[n1029](n1029_locality_of_irreversible_change.md) §12、[n1034](n1034_universal_limits_of_observation_and_change.md) の整数 Heisenberg 群上の固定系拡張）、3 値共有型 1 個での全未知文脈交換の一様有限打切り条件 **`A13`**（[n1031](n1031_irreversible_change_and_distributed_detection.md)、[n1032](n1032_exchange_invariants_and_the_geometry_of_repair.md)）、閉路グラフ上の相関統合容量と三角形 3 部門独立承認容量 **`X1`**（[n1030](n1030_the_cost_of_irreversible_integration.md) §12、[n1033](n1033_composition_information_and_the_dynamics_of_repair.md) `X1`：$\log_2(5)/9$ 対 $1/3$）、および交差変更に対する局所変更証明書 `.pcc` のサイズ下界（[n1027](n1027_shigure_v2_mathematical_foundations.md) §5.3d）。
- **$\Phi$ での位置**：局所試験の直積と共同応答の差、および接点による応答の遮断条件。

---

### 第 5 問　局所検査からの大域最小コスト近似

> **全体を一度に扱えない大きな実現族において、限られた範囲の局所検査と有限件の同時試行だけから、全域での一件あたり最小実装・修復コストを任意の精度で求められるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  大規模システムでは、どの解析手法も全体の状態空間を一括して扱うことはできない。本定理が成り立てば、変更周辺のどれだけの範囲と何件の同時シナリオを検査すれば全域での 1 件あたり最小コストを精度保証付きで近似できるか、またどの構造が大域近似を計算不能にするかが決まる。AI 駆動開発では、有限のコンテキスト窓しか持たない AI と `ArchSig` が、数億行規模のコードベースでも局所読解と少数シナリオの計算だけで大域最小コストへ到達するための必要十分条件が得られる。
- **前提・反例・既解決との切り分け**：
  原点 1 箇所の全次数展開では誤差 0 なのに大域では全本数で誤差率 1 になる $tX^2 + X - I$（[n1035](n1035_effective_radii_and_asymptotic_matrix_ranks.md) §5.2）、近似半径に $\epsilon 4^{1/\epsilon}$ を要する指数爆発系（同 定理344）、局所改善が全体性能を悪化させる Braess 二重逆説（[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) Playground 5）がある。[n1035](n1035_effective_radii_and_asymptotic_matrix_ranks.md) により最大階数側 `(88)`、4 方向以下（定理367）、場所選択 $r$ の消去（定理1）は解決済みであり、結び 1 の同値定理が示すとおり全域最小費用の一様近似は論理的に直交する `(92)` と `(91)` の 2 成分に分かれる。それぞれに独立の解決基準を置く。
- **SHIGURE での最初の試金石**：
  共通の最小舞台（2 文字線形ペンシル、または 5 方向 $\{u, v, u+v, w, w+v\}$ の 3 列階数 1 行線形行列）における **Part A `(92)`**（定数体 $k$ 上の漸近最小階数 $\mathfrak{r}_k$ の一様計算、特に三色グラフ $a(G_X) = 3 \Rightarrow h_k(G_X) = 3$：[n1035](n1035_effective_radii_and_asymptotic_matrix_ranks.md) 定理329）と **Part B `(91)`**（3 変数局所環 $A_3$ 上の有効誤差因子ジェット次数の選択）、および離散最小横断数 $\tau(\mathcal{H}_o)$ の FPT・近似率限界。
- **$\Phi$ での位置**：定量的・計算可能な稠密性（試験場所と並列本数の 2 軸）。

---

### 第 6 問　抽象化に沿う変更の持ち上げと複雑性の下界

> **詳細を忘れた抽象モデル上の変更を、変更の合成や合流まで保ったまま具体実現へ一貫して持ち上げられるのはいつか。中間層を何度細かく分けても消せない具体実現の最小規模を何が決めるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  ソフトウェア設計は抽象仕様と詳細実装の階層に支えられているが、単発の仕様変更は実装できても複数変更の合成や合流で詳細側の状態割当が破綻することがある。本定理が成り立てば、抽象層での変更を合流まで保って一貫して詳細へ落とせる条件と、中間層やマイクロサービスをどれだけ細かく分割しても消せない本質的な状態コストの下界が決まる。AI 駆動開発では、人間が仕様を更新し AI が詳細コードを合成する仕様駆動開発（Spec-Driven Development）が合流で破綻しない条件を仕様段階で検査でき、無意味な多層化を防げる。
- **前提・反例・既解決との切り分け**：
  仕様上の合流を 1 つずつ実装できても全合流に共通の状態割当が存在しない反例（[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) 冒頭）や、閉路を含む内部矢の縮約が余分な $H^1 \cong \mathbb{Z}$ を生む反例（[n1027](n1027_shigure_v2_mathematical_foundations.md) 定理5.3a）がある。また基準解も可視構造制限もない有限比較表からの逆実現判定は高さ 2・1 ビット・各段 1 点でも r.e. 完全（[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) §60.38, §60.89）である一方、1 つの整合解を与えれば多項式時間になる（同 §60.42）。
- **SHIGURE での最初の試金石**：
  多引数部分商・閉路忘却における解族輸送の充満忠実性と **Beck–Chevalley `mate` の可逆性**（[第8章](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) 問題8.19、[第9章](../aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) 問題9.17・9.18、[第11章](../aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) 問題11.19、[第12章](../aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md) 問題12.12、[第14章](../aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) 問題14.12、[第15章](../aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md) 問題15.10・15.11、[第16章](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 問題16.19）、および [n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) の **第一候補**（重心細分不変な最小核ビット数の線形下界 $\log_2 F_\infty(a) \ge ca$）・**第二候補**（2 ビット自己同型の最小指数の計算可能上界 $2^{b(N)}$）・**第四候補**（奇素数合流状態数比 $d_{\mathrm{all}} = p(d_{\mathrm{fail}} - 1) + 1$）・**第五候補 `P033`**（2 色平面二分木の `mate` 同型判定葉数上限 $B$）。
- **$\Phi$ での位置**：$\Phi$ の充満性と、商（抽象化）からの降下障害・像の実現費用。

---

### 第 7 問　先読みなしの選択・硬直化と新抽象の逆算

> **次の要求を知らないまま不可逆な変更を重ねるとき、将来の選択肢を失わない最小の備えは何か。毎回の最小コスト変更がなぜ硬直化を生み、外部の意味を保ってそれを解消する最適な中間抽象を逆算できるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  将来の要求が分からないまま、毎回その時点で最も安い修正を重ねると、どの時点でも仕様違反はゼロなのに変更コストが急増して硬直化（技術的負債）に陥る。本定理が成り立てば、将来の変更余地を狭める修正を見分け、技術的負債の損益分岐点 $K^*$ を予測し、外部の振る舞いを保ったまま変更の自由度を回復する中間抽象を構造から導ける。AI 駆動開発では、同じテストに合格した複数の AI 生成案を「次の仕様変更に対応できる範囲と費用」で比較し、さらに無意味な過剰ラッパーではなく密結合を根本から解きほぐす新しい中間概念を AI が自動構成するリファクタリングへつながる。
- **前提・反例・既解決との切り分け**：
  要求別の可否・最小費用・成功案数が一致するのに先読みなしの全要求対応可否が分かれる反例（§3.2、[n1034](n1034_universal_limits_of_observation_and_change.md) §15.3・K15/K16）、毎回 Law 適合・最小コストのパッチを選び一時施策を 100% 撤去しても内部の偏りが残って特異点に落ち次機能コストが 5 倍〜21 倍に跳ね上がる反例（[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 2–4、[n1027](n1027_shigure_v2_mathematical_foundations.md) 定理3.3）、進化余地を増やさない過剰抽象 $\Delta E = 0,\ \Delta G = +k$（[n1027](n1027_shigure_v2_mathematical_foundations.md) 定理3.8）がある。
- **SHIGURE での最初の試金石**：
  §3.2 の多段階拡張（履歴による要求制限と部分観測下の履歴成長分類：[n1034](n1034_universal_limits_of_observation_and_change.md) S1–S4）、制限米田対数濃度 $\log \#\operatorname{Hom}(Z, -)$ の非負結合による双対観測価格近似 **`I1 / B18`**（[n1032](n1032_exchange_invariants_and_the_geometry_of_repair.md) B18、[n1033](n1033_composition_information_and_the_dynamics_of_repair.md) `I5`：最小標的 $\mathbb{Z}/32\mathbb{Z}$；第5問 `(92)` の双対）と観測切替記録容量 **`R16`**（$C_4 \oplus \mathbb{F}_2^4$ の $8/3$ 予想：[n1034](n1034_universal_limits_of_observation_and_change.md)）、仕様空間大域の超局所特異台 $SS(\mathcal{F}) \subset T^*\mathcal{L}$・消滅サイクルと Bridgeland 壁越え（[n1027](n1027_shigure_v2_mathematical_foundations.md) **問題6.2, 6.4**）、および一般の密結合イデアル $I \subset \mathbb{Z}[z]$ から $\mathbf{R}\pi_*\mathcal{O} \simeq \mathcal{O}$ を保ち $\tau(\mathcal{H}_o)$ を極小化する**最適導来ブローアップ中心 $Z^{\mathrm{der}}$ の逆算合成**（[n1027](n1027_shigure_v2_mathematical_foundations.md) §3.5）。
- **$\Phi$ での位置**：不可逆な軌道上の応答保存、特異台横断、および内部表現の非等長変換（SFT 統合の核）。

---

### 第 8 問　資源と退路を守る移行経路の貼り合わせ

> **一時資源の上限と常時引き返せる退路を守りながら、相手の手順が決まる前に各部分で何を残せば、個体の対応まで整合する全体の最適移行経路を組み立てられるか。どれだけの予備資源で行き詰まりが消えるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  稼働中の大規模システムを段階的に移行するとき、各チームが自部門で最も費用や一時資源の少ない案だけに絞った結果、全体として実行可能な移行経路が消滅したり、途中の資源枯渇やロールバック不能（詰み）で世代混在のまま停止したりする事故が起きる。本定理が成り立てば、各部分が残すべき最小の経路・比較データと、行き詰まりを解消する予備資源の下界が決まる。AI 駆動開発では、複数リポジトリ・複数サービスにまたがる大規模刷新において、ダウンタイムゼロ・資源上限厳守・常時ロールバック保証つきの段階的移行計画を自動合成できる。
- **前提・反例・既解決との切り分け**：
  [n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) で 1 資源は完全解決（§12）したが、一般の多資源（T4）や非有界自己同型（N13）の有限試験判定は $\Sigma^0_2$ 完全であり、当初の候補 Ⅱ は **Thue–Morse 列（N12）**（局所最適値切り捨て D2 $\to$ 同点経路切り捨て W31 $\to$ 名前付け直しの合成積切り捨て N12 の第 3 段の罠）で反証済みである。また静的合格する最小パッチが再生資源（サイフォン）を枯渇させ数手後に全面停止を起こす反例がある（[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md) Playground 3）。
- **SHIGURE での最初の試金石**：
  [n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) **候補 Ⅱ 修正版（§18.11）**（素数位数共有群 $C_p$ の一度の直列接続で 1 箇所反復の有限階数性から 4 群直積同型 `(N11)` が出るか；最小標的は $p = 2,\ [G, G] \subseteq Z(G),\ g^4 = 1$ の交換子直交 2 成分系 §18.11.5）、多資源許容表の中間領域二分法（同 §14.8）、幅 1 経路空間の高次サイクル消滅容量比 **`R13`**（$\lfloor(1 + 1/\lceil(k+1)/2\rceil)b\rfloor$）、および長さ無制限の局所木分解からの最適経路 groupoid 再構成（[付録E](../aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 問題E.1①②）。
- **$\Phi$ での位置**：応答空間 $\mathcal{S}$ の高次構造（経路、経路間の比較・再同定、資源制約）。

---

### 第 9 問　連続・局所緩和と離散整数実現のギャップ

> **実数への緩和でも、あらゆる素数冪でのモジュラ検査でも解ける Law と修復が、整数の実現ではなぜ破綻するのか。何件をまとめて処理し、何ビットの精度を持てば、整数でも無駄なく実現できるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  浮動小数点や線形計画緩和での近似設計や、単体環境でのビット幅ごとの検査をすべて通過したにもかかわらず、実運用の離散整数（通貨の最小単位での精算端数、固定小数点演算、不可分なサーバ台数やクォーラム割当）で大域破綻するバグが繰り返し発生する。本定理が成り立てば、連続・局所緩和と整数実現の間の障害を分類・計算し、超過コストを消す最適なバッチ件数と必要ビット幅を算出できる。AI 駆動開発では、連続最適化や量子化 AI を含む実運用コードの生成時に、離散整合性の大域破綻を設計段階で根絶できる。
- **前提・反例・既解決との切り分け**：
  分割パッチ蓄積による 1.00 ドル（100 セント）決済不能（[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 1・4）などの**線形**整数系 $Ju = b$ は Smith 標準形と [n1027](n1027_shigure_v2_mathematical_foundations.md) 定理2.7 で解決済みである。未解決の本丸は、全素数冪 $\mathbb{Z}_p$ と実数 $\mathbb{R}$ で局所修復・最小状態実現が存在するのに大域 $\mathbb{Z}$ で破綻する**非線形多項式 Law 系**（[n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) §16.8）と、任意の非零加法部分モノイド $S \subseteq \mathbb{N}$ が達成件数集合として現れる並列バッチ現象（同 §15.13）の逆問題にある。
- **SHIGURE での最初の試金石**：
  [n1027](n1027_shigure_v2_mathematical_foundations.md) **問題6.3** および [n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) §16.8（$\overline{\mathrm{Spec}\,\mathbb{Z}}$ 上の算術修復 Tate–Shafarevich 障害群と高次 Arakelov / Faltings ビット幅評価）、[n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) **§15.13 逆問題**（整数観測表からの達成件数モノイド $S_d(\mathbb{Z}, Y)$ の最小生成系決定）、混合標数ねじれ拡大の分裂 **`C19`**（[n1032](n1032_exchange_invariants_and_the_geometry_of_repair.md) §3.4、[n1033](n1033_composition_information_and_the_dynamics_of_repair.md)）、および非平坦選言定義域と係数変更の交換条件（[第14章](../aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) 問題14.11）。
- **$\Phi$ での位置**：基底環 $\mathbb{Z}$・混合標数に沿う係数変更に伴う障害。

---

### 第 10 問　動く語彙・担体と自己更新する検証の安定性

> **Atom の分裂・合流や Law・語彙自体の変化をまたいで、有限の履歴から個体と変更の同一性をいつ復元でき、異なる語彙の二体系を結ぶ最小の共通拡張はどう作れるか。検証規則自身が次世代の検証を承認する系は、いつ暴走や突然の崩壊を免れるか。**

- **ソフトウェア工学への帰結と AI 駆動開発への応用**：
  長期運用されるソフトウェアでは、データモデルや概念（語彙）そのものが分裂・統合・改訂され、異なる語彙を持つ外部システムとの接続や、レビュー基準・CI 規則自体の世代交代が続く。本定理が成り立てば、語彙と担体が変動する系で個体と変更の同一性を有限の履歴窓から追跡する条件、異種体系を結ぶ最小ブリッジ仕様の構成法、自己更新する検証網が暴走や突然の信頼崩壊（1 次相転移）を避ける条件が定まる。AI 駆動開発では、ドメイン語彙が進化し AI レビュア自身が次世代の検証ルールを更新・相互承認する長期自律開発において、崩壊しないガバナンスを設計できる。
- **前提・反例・既解決との切り分け**：
  各時点の個体数だけを追うと合流深さを失い（[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) A4）、相互認証する検証ネットワークは密度 $p_c = 27/32$ を割った瞬間に生存核が $2/3 \to 0$ へ不連続崩壊する（[n1034](n1034_universal_limits_of_observation_and_change.md) `P12–P14`）。[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) において有限対角（G23）・fppf gerbe（G28）・標数 0 簡約群 $\mathrm{GL}_d$ 商（G29）の周期再構成は解決済みであり、未解決の核は**固定化群がジャンプする非簡約作用**と明示的先読み上界にある。
- **SHIGURE での最初の試金石**：
  [n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) **候補 Ⅰ（§17.1, §17.7）** の最小未決標的である**標数 0 の非簡約加法群商 $[\mathbb{A}^m / \mathbb{G}_a]$（$x = 0$ で固定化群が増加）**での $(3) \Rightarrow (2)$ と合流木積の低精度像一致 `W14`（同 §6.6.7）、異語彙間の普遍最小ブリッジ拡張理論 $\mathbb{T} \to \widetilde{\mathbb{T}} \leftarrow \mathbb{T}'$（[付録E](../aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) 問題E.1④；併せて [第6章](../aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md) 問題6.11、[第7章](../aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md) 問題7.13、[第8章](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) 問題8.10、[第10章](../aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md) 問題10.11、[第16章](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) 問題16.17、[n1027](n1027_shigure_v2_mathematical_foundations.md) 問題6.1・6.5 前半）、および後任検証器選択の極限成長比 **$\sqrt{2}$・周期 1 予想 `Ⅱh (22o)`** と相互認証網の崩壊安定性（[n1034](n1034_universal_limits_of_observation_and_change.md) §6, §11）。
- **$\Phi$ での位置**：圏 $(\mathcal{C}, \mathcal{T})$ と担体・検証器自体が動く族の表現可能性と安定性。

---

## 5. 連動構造と進め方

### 5.1 10 の大問題の連動構造

```mermaid
flowchart TD
    T1["第1問: 未来同値と有限整合の大域化"] --> T3["第3問: 見かけの適合の分離と変更列の有限決定"]
    T2["第2問: 最小観測と秘密保存診断"] --> T3
    T1 --> T4["第4問: 変更波及の封じ込めと並列統合容量"]
    T2 --> T5["第5問: 局所検査からの大域最小コスト近似"]
    T4 --> T7["第7問: 先読みなしの選択・硬直化と新抽象の逆算"]
    T6["第6問: 抽象化に沿う変更の持ち上げと複雑性の下界"] --> T8["第8問: 資源と退路を守る移行経路の貼り合わせ"]
    T5 --> T9["第9問: 連続・局所緩和と離散整数実現のギャップ"]
    T7 --> T8
    T6 --> T10["第10問: 動く語彙・担体と自己更新する検証の安定性"]
    T8 --> T10
```

### 5.2 他の問題を進展させる要石

1. **第 1 問 × 第 2 問（制限米田 $\Phi$ の土台確定）**：$\mathcal{C}$ の射として何を取り、試験圏 $\mathcal{T}$ にどの変更先行試験を入れれば設計が分離できるかが定まると、残りの全問題で「何を同じ未来とみなすか」の基準が固定される。
2. **第 6 問（2-射・比較の合成を保つ核の下界）**：対象や最小費用（1-切断）だけを見れば単純なのに、自己同型・再同定（2-射）の合成まで保つと巨大な核や無限階数が強制される現象が、第 6 問（[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) §61）、第 8 問（[n1039](n1039_dynamic_support_profiles_and_optimal_path_gluing.md) §18 の N10–N12）、第 10 問（同 §17 の比較降下）に共通して現れている。細分不変な比較費用の不変量が掴めると、応答 $\mathcal{S}$ に何を残せば貼り合わせられるかが連鎖的に進む。
3. **第 4 問の位置付き極小矛盾 `B1`**：[n1032](n1032_exchange_invariants_and_the_geometry_of_repair.md) §8.2 が示すとおり、極小矛盾・穿孔立方体障害 $\mathfrak{o}_d$・単項式 $\mathrm{Tor}_1$・消滅コホモロジー重み 0 部分の一致は、並列統合容量（第 4 問）、大域最小コスト近似（第 5 問）、消滅サイクルによる壁越え（第 7 問）をつなぐ交差点になっている。

### 5.3 最初に着手する標的と基本手順

各問に取り組むときは、まず具体例を 1 つ選び、許容する操作・観測できる量・保存したい性質を明記したうえで、既存数学で解ける範囲と残る難所を切り分ける。特に「上限の存在」と「上限を計算する手続きの存在」は分けて問う。

- **主軸の第一歩（第 1 問・第 2 問・第 7 問の接点）**：
  [n1036](n1036_nonlinear_minimal_realization_and_law_discovery.md) 冒頭の $(x, x+y^2)$ 対 $(x, x(1+y))$ の上で変更先行試験の圏 $\mathcal{T}$ と制限米田関手 $\Phi$ の最小モデルを固定しつつ、最初の未解決命題として**平面の平行 2 射 $(x,z), (2x,z)$ における $L(P)$ と $C_\infty(P)$ の一致・乖離（北極星 Ⅱ `(20.2)`）**に挑む。あわせて §3.2 の二段階モデルを三段階・合流付きへ広げ、どの段の案を数えれば先読みなしの方策を復元できるかを調べる。
- **並行して攻めやすい閉じた独立標的**：
  定式化が閉じており小次元の検算と往復しやすい標的として、**第 6 問（[n1038](n1038_irreversible_translation_and_multiary_partial_quotients.md) 第一候補：$\log_2 F_\infty(a) \ge ca$）** または **第 3 問（[n1037](n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) 予想 A：$N = 4$ での普遍アフィン語長上界の決定）** が適している。

---

## 付録：現行数学本文の明示的「問題 X.Y」全 22 問との対応表

[代数幾何的 AAT 数学本文](../aat/algebraic_geometric_theory/README.md)（全 24 章・付録 A–E）に明示されている全 22 問は、[n1027](n1027_shigure_v2_mathematical_foundations.md) §7.1 に掲載されていた 6 問（6.11, 11.19, 12.12, 20.12, 21.10, 24.8）を含め、すべて上記 10 問のいずれかに帰属する。

| 数学本文の問題 | 主題 | 残っている未解決の核心 | 帰属先 |
| --- | --- | --- | --- |
| [問題 3.9](../aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md) | 値の有限断片による完全な記述 | 制限問い合わせ族 $\mathcal{T}$ のみから `witness` の枠外逃避を防ぎ $\mathcal{A}_{\mathbb{T}} \xrightarrow{\sim} \varprojlim \mathcal{F}_i$ を得る条件 | 第 1 問 |
| [問題 6.11](../aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md) | 一般の実現族の表示条件 | 台プロファイル変動族のスタック表現とフレーム変動逆系の ind-/pro-表示 | 第 10 問 |
| [問題 7.13](../aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md) | 一般の実現方式の表現 | 関係・部分定義域・無限担体における全状態射と比較射の幾何的表示 | 第 10 問 |
| [問題 8.10](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) | 一般の許容規則の完全性 | 意味的許容変更 $\mathrm{Adm}_H$ に対する構文生成系 $\mathrm{Syn}_H$ の完全性と正規形 | 第 10 問（第 4 問関連） |
| [問題 8.19](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md) | 修復作用との比較 | 非可換核・大域非線形修復作用に対する原始意味射の図式補完ファイバー同値 | 第 6 問 |
| [問題 9.17](../aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) | 多項部分操作を含む商と代表選択 | 多引数積 $S_1 \times \cdots \times S_k$ 上の部分定義域と成分別商の同時分類 | 第 6 問 |
| [問題 9.18](../aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) | 持ち上げの整合する選択 | 非可換核における合成保存 1-切断の全解分類と表示変更下の自然性 | 第 6 問 |
| [問題 10.11](../aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md) | 実現クラスと一般規則の局所性 | 無限宣言系の局所分裂複製実現の単一開被覆同時分裂と選択 `witness` の `descent` 分離 | 第 1 問 / 第 10 問 |
| [問題 11.19](../aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) | 射影の核が可換でない修復 | 3 次以上の非中心・非可換核および大域非線形操作での範囲相対修復生成と比較関手 | 第 6 問 |
| [問題 12.12](../aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md) | 一般の非線形・非可換な持ち上げ比較 | 巡回操作適用族を越える SAGA 二重完全性の成立限界と可換コホモロジー帰着条件 | 第 6 問 / 第 10 問 |
| [問題 13.10](../aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md) | 相対再構成と検査規則 | 4 出力別の有限断片決定、一般非可算図式の高次 $R^p\lim$（$p \ge 2$）、非全射制限塔の写像錐 | 第 1 問（第 10 問関連） |
| [問題 14.11](../aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) | 非線形・選言定義域と係数変更の交換 | 選言・非線形存在量化定義域（非平坦商を含む）での理論引き戻しと係数変更の交換 | 第 9 問 |
| [問題 14.12](../aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md) | 非可逆 view 変更・辺忘却と解族関手 | 閉路を含む辺忘却や非可逆 view 変更で解族輸送関手が充満・忠実・本質的全射となる条件 | 第 6 問 |
| [問題 15.10](../aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md) | 非可逆変更の 2-ファイバーの原始表示 | 正規化関手 $\mathcal{N}^\to$ に沿う非可逆変更射と全比較射の持ち上げ判定 | 第 6 問 |
| [問題 15.11](../aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md) | 不完全な理論解釈における `mate` の可逆性 | 不完全な等式理論解釈（部分定義域を含む）での Beck–Chevalley `mate` 可逆性判定 | 第 6 問 |
| [問題 16.17](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) | 一般関係係数・無限セル系の零性反映 | 非自明な係数輸送を持つ一般関係係数・無限セル系での障害の零性反映条件 | 第 10 問 |
| [問題 16.18](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) | 診断比較からの修復 groupoid 全回復 | Law 値診断複体 $D_q$ への比較から修復対象と次数 0 再同定（2-射）を全回復する条件 | 第 1 問 |
| [問題 16.19](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md) | 実現商上の診断と値域輸送根診断の降下 | 値域自体がゲージ輸送される一般の有限根・スペクトル診断の商スタック降下 | 第 6 問 |
| [問題 20.12](../aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md) | 解の族における選択 | 一般解族における観測ファイバー共通候補・groupoid 自然切断・大域正則切断の存在条件 | 第 2 問（第 9 問関連） |
| [問題 21.10](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md) | 一般の解の族における必要情報 | 非線形・整数族で具体解・同型類・全解 groupoid・正則切断を出力する最適質問数 | 第 2 問 |
| [問題 24.8](../aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) | 数量評価とガードの符号化 | 全域多項式操作の一様語長明示評価とガード付き・非冪等生成系の停止分類 | 第 3 問 |
| [問題 E.1](../aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md) | 局所合成と最適経路・普遍最小共通拡張 | 無限候補・長さ無制限の局所木分解からの最適経路 groupoid 復元と普遍最小ブリッジ理論 $\widetilde{\mathbb{T}}$ | ①② 第 8 問 / ④ 第 10 問 |
