# n1023: SHIGURE v2 と ArchSig v0.7.0 — ソフトウェア進化の計算可能幾何と段階的法則化

[研究の全体目標](../research_goal.md)、現行の[代数幾何的 AAT 数学本文（全7部24章・付録A–E）](../aat/algebraic_geometric_theory/README.md)、[SHIGURE 表現可能性設計（n1019）](n1019_shigure_representability_design.md)・[多項式特殊化（n1020）](n1020_shigure_polynomial_specializations.md)、[統合ツールスイート構想（n1021）](n1021_unified_tool_suite_rising_sea.md)、および[ソフトウェアの場の理論（SFT）](../sft/software_field_theory.md)を土台に、次世代の数学体系 **SHIGURE v2** と単一計算基盤 **ArchSig v0.7.0** の統合設計をまとめる。

> **AI が瞬時に生成するのは個別の局所実装候補（How）であるが、開発の継続と統治を支えるのは、解の全体・残された自由度・変更が波及しない根拠・貼り合わせの障害という「成り立つ理由（Why）」の幾何である。**
> **SHIGURE v2 は空間の代数幾何を導来・非可換・部分構造・算術的深部へ拡張するとともに、SFT（進化・組織・統治の力学）を自身の内部幾何として吸収し、小規模な試作から大規模基幹システムの長期進化までを単一のエンジン ArchSig v0.7.0 で計算可能にする。**

本構想の骨格となる設計決定は次の 2 点である。

1. **SFT（進化・組織・統治の力学）の SHIGURE v2 本体への完全統合**:
   従来は上位の別枠組みとして記述されていた SFT を、SHIGURE v2 における動く仕様モジュライ上の接続・刻み付き許容経路スタック・Fitting 小行列式退化による内生骨化力学・ブローアップ逆設計・二複体相対 Conway 障害・源独立計器による閉ループ統治へと統合する。
2. **FieldSig の廃止と ArchSig v0.7.0（＋導出証書 `.pcc`）への一本化**:
   旧 FieldSig を廃止し、空間構造の診断・修復・観測計画から時間方向の軌道曲率・段階移行・証明携帯変更（Proof-Carrying Change: `.pcc`）までを、単一バイナリ `archsig`・3 つの基本入力（`*.atoms` / `*.law` / `*.archmap`；鮮度ロック `archsig.lock` 付き）から構築する単一 `UnifiedIR`・および `certify` 導出出力証書 `*.pcc` へ一本化する。

主張種別の区分は [AAT / Lean guideline](../aat/guideline.md#lean-status-discipline) に従う。現行数学本文（第1〜24章・付録A–E：紙上証明済み）、`Formal/SHIGURE/` 本線で機械検証済みの範囲（単一の定義元として [`Formal/SHIGURE.lean`](../../Formal/SHIGURE.lean) および公理監査 [`Formal/SHIGURE/AxiomAudit.lean`](../../Formal/SHIGURE/AxiomAudit.lean) を直接参照；進行中の節単位内訳はステートレス規律に従い本文書に固定列挙しない）、`research/lean/ResearchLean/` 側で機械検証済みの `unported (Research-proved)` 定理（[G-137](../../research/goals/G-137-aat-safe-coarsening-order.md)・[G-sft-conway-01](../../research/goals/G-sft-conway-01.md) 等）、本ノートで新たに設定する SHIGURE v2 の数学目標（`future proof obligation`）、ArchSig v0.7.0 の処理系設計・性能目標、ならびに事前登録型の実証仮説（`empirical hypothesis`）を混同せず明示して記述する。なお本ノートは `docs/note/`（Tier 4）の構想設計メモであり、本構想に基づいて保護対象や Tier 1/2 文書を更新する際は [保護対象(3条件)](../workflow/guideline.md#保護対象3条件) の手続きに従い、① Tier 1 [研究の全体目標](../research_goal.md) と関連上位案内（[AGENTS.md](../../AGENTS.md)・[docs/README.md](../README.md)・[SFT guideline](../sft/guideline.md)・[Tooling guideline](../tool/guideline.md)）の層分担規定を SHIGURE v2＋単一 `ArchSig` 体系へ改訂し、② 現行 [SFT 本文](../sft/software_field_theory.md) の既定義純粋数学核（開発系 $`\mathfrak{D}`$・開発トレース圏 $`\mathcal{T}_E`$・挙動空間 $`\mathfrak{T}(\mathfrak{D}, \Pi)`$・計器零化条件 $`\mathrm{Ann}(\mathfrak{M})=0`$ 等；同第V部で未確定研究課題とされていた一般 Conway 障害類は先行 `unported (Research-proved)` 有限二被覆基盤 `G-sft-conway-01` を踏まえ本構想の第38章で新規 `future proof obligation` として定式化）は二重定義を残さず Tier 1 数学本文（第35〜38章・付録F）を単一の純粋数学定義元として移管・統合した上で、`docs/sft/` 側は工学・組織解釈対応（`aat_interface.md` 改訂）と実証仮説台帳（H1–H9）に純化する。

---

## 1. 大統一の骨格：7 つの深層数学的同一性と記号規約

### 1.1 7 つの深層数学的同一性

個別機能の無秩序な並立を避けるため、SHIGURE v2 は以下の 7 つの数学的同一性によって空間・資源・算術・観測・時間進化を単一の体系に束ねる。

```mermaid
flowchart TD
  subgraph V1["現行基盤: SHIGURE v1 (第I〜VII部: 第1〜24章・付録A–E)"]
    B0["複製/テンソル実現 ・ 商1-スタック [X/G] ・ 2方向Descent<br/>アリアドネ相対修復 C_S ・ 観測二核定理と三項保存則 ・ 有限Hankel復元と一様語長 B"]
  end

  subgraph P8["第VIII部 (第25–27章): 導来・高次・非可換の意味空間"]
    M1["自由多重平方零 k-並列干渉 o_k<br/>導来仮想次元保存則"]
    M2["Peiffer交叉加群 2-Descent<br/>fppf/エタールねじれ実現"]
    M3["非可換表現スタック [Rep_n(A)/G_n]<br/>King θ-安定モジュライと非可換Fliess復元"]
  end

  subgraph P9["第IX部 (第28–30章): 資源・エフェクト・半代数ガード・開放系"]
    M4["分数権限PCM余代数 H_R(X, Γ_N)<br/>共単位保存線形資産群とSagaホロノミー I_Hol"]
    M5["冪零保持・構文的厳密有理SOS<br/>決定可能/証書検算/決定不能階層"]
    M6["Quantale豊穣 Lax二重スタック<br/>Weil制限による最弱環境仮定 A_min"]
  end

  subgraph P10["第X部 (第31–34章): 段階的法則化・能動結晶化・情報流・算術縮約"]
    M7["4軸開世界精度半順序 (G, ⊑)<br/>段階的単調保証定理"]
    M8["普遍雛形導来ファイバー積引き戻し<br/>k-点閉イデアル束の能動結晶化"]
    M9["純粋マスク核層 N_l<br/>多源集約漏洩コホモロジー"]
    M10["付値トロピカル扇・静的Nice木Schur補元<br/>離散アラケロフ高さ h_Ar・Koszul階数跳躍"]
  end

  subgraph P11["第XI部 (第35–37章): 進化時空・逆ブローアップ・可逆移行 (SFT統合核1)"]
    M11["動く仕様 π: M → L の接続 ∇<br/>順序曲率 F_∇ と刻み付き経路降下"]
    M12["Fitting骨化と算術・グラフコスト下界<br/>Z-ブローアップ逆設計と損益分岐 K*"]
    M13["動的合同葉層 R_slack のヒステリシス・レンズ<br/>最小補償ログ容量と退路保証移行"]
  end

  subgraph P12["第XII部 (第38章 + 純粋数学付録F): 統治双対と依存GAT証書理論 (SFT統合核2)"]
    M14["二複体相対Conway障害・源独立計器切断 M*<br/>焦点2次元商 Q*_F ↔ 最小十分コンテキスト C*_T 双対<br/>2段短完全列退化分類・5段依存GAT G_PCC"]
  end

  V1 --> P8
  P8 --> P9
  P9 --> P10
  P8 --> P11
  P10 --> P11
  P10 --> P12
  P11 --> P12
```

| 統一軸 | 統合される諸現象 | 単一の数学的実体 |
| --- | --- | --- |
| **1. 空間の統一** | 導来商スタック、非可換表現スタック、共単位保存線形資産スタック、fppf／エタールねじれ実現 | Law 代数 $`\mathcal{A}`$ の導来表現スキームを許容構造 2-群 $`\mathcal{G}`$（$`\mathrm{GL}_{\boldsymbol{n}}`$、共単位保存部分群 $`G_{\boldsymbol{n}}^{\mathrm{lin}}`$、Peiffer 交叉加群）で割った構造相対・導来表現スタック $`\mathbb{R}\mathcal{M}_{\mathcal{G}}(\mathcal{A})`$ |
| **2. 曲率とホロノミーの統一** | 仕様変更 $`A\to B`$ / $`B\to A`$ の順序依存残差、分散 Saga の未回収補償、並行実行の Foata 交換子 | 経路亜群上の平行輸送における **2-cell 非可換曲率残差** の 3 断面（仕様モジュライ $`\mathcal{L}`$ 上の $`F_\nabla`$、Kleisli 閉路上の $`I_{\mathrm{Hol}}`$、並行インターリーブ上の $`[T_\alpha, T_\beta]`$） |
| **3. 揺れ・近似・段階導入の統一** | LLM 読解の粒度正規化、TLA+ Stuttering 精錬、許容残差バジェット、Day 1 $`\to`$ Year 10 の段階的法則化 | 許容残差部分モノイド錐 $`\mathcal{K}`$（Lawvere quantale）で豊穣化された **Lax 二重スタック** とその上の 4 軸開世界精度半順序 $`(\mathbb{G}, \sqsubseteq)`$ |
| **4. 不等式・縮約・計画の統一** | 半代数ガード不変錐、極小変更範囲×最小費用アリアドネ扇、ガウス消去ゼロの差分局所消去、段階移行 DP | 半代数スキーム対の非アルキメデス付値退化（トロピカル多面体扇）と、静的 Nice 木分解上の作用素・右辺分離 Schur 補元／$`(\min, +)`$ 順像 |
| **5. 特異点・診断・逆設計の統一** | 滑らか追従、技術的負債の骨化利子、退化モックテスト摘発、中間抽象 sort 導入リファクタリング | 相対余接複体 $`\mathbb{L}_{\mathcal{M}/\mathcal{L}}`$ の **Fitting 小行列式階層**（相対次元 $`s`$ に対する $`D(\mathrm{Fitt}_s)`$＝接続と Schur 更新、$`V(\mathrm{Fitt}_s)`$ 接近＝内生コスト発散、特殊化での Koszul 階数跳躍＝退化モック摘発、Grassmannian ブローアップ＝中間 sort 導入） |
| **6. 順問題と逆問題の統一** | 少数具体例からの能動 Law 結晶化、開放系ゲームの最弱環境仮定、人間認知圧縮と AI コンテキスト切り出し | $`k`$-点閉イデアル束の Macaulay 評価双対、環境射に沿う **Weil 制限 $`\Pi_{E/X}`$**、および焦点 2 次元商 $`\mathcal{Q}^*_F \leftrightarrow`$ 最小十分コンテキスト $`\mathcal{C}^*_T`$ の余極限・極限双対 |
| **7. 全証書の統一コンテナ** | 高次マージアダプタ、厳密有理 SOS、ホロノミー消滅、無効化錐外ゼロ影響証明、退化監査 | **5 段依存一般化代数理論（GAT）$`\mathbb{G}_{\mathrm{PCC}}`$** の閉項（`.pcc` 証明書）と決定完全な多視点商射影 |

### 1.2 記号衝突を防ぐ統一表記規約（Notation Lock）

現行数学本文の[共通記号](../aat/algebraic_geometric_theory/notation.md)および [SFT 本文](../sft/software_field_theory.md)との衝突を避けるため、拡張領域では以下の表記を固定する。

1. **カリグラフィー $`\mathcal{C}`$ とタスク組 $`T`$ の峻別**: 第11章の範囲制限相対修復複体は立体次数付き **$`C_S^\bullet`$**、第8章の許容変更亜群は **$`\mathcal{C}_H`$**、タスク $`T = (x_0, \mathcal{L}_{\mathrm{inv}}, H, \Phi_{\mathrm{goal}})`$（$`x_0`$：基点状態、$`\mathcal{L}_{\mathrm{inv}}`$：維持すべき不変 Law 族、$`H`$：変更許可対象範囲、$`\Phi_{\mathrm{goal}}`$：第18章・第31章の部分提示 $`P`$ と区別したタスク目標事後条件）に対するエージェント用最小十分コンテキスト組は必ず上付き $`*`$ と添字を伴う **$`\mathcal{C}^*_T = (x_0|_{U_H}, \Sigma_\partial, \mathcal{E}_\partial(T), H, \Phi_{\mathrm{goal}})`$**（$`U_H`$ は $`H`$ の編集対象局所開近傍、$`\Sigma_\partial`$ は外部領域との極小セパレータ公開変数、$`\mathcal{E}_\partial(T)`$ は $`\Sigma_\partial`$ 上の量化子消去済み有効理論）、非全射層射 $`\tau_*`$ の退化余核層は **$`\mathcal{C}^{\mathrm{cok}}_\tau`$**（核層は **$`\mathcal{K}^{\ker}_\tau`$**）と表記する。
2. **$`\mathcal{N}`$ と $`\mathcal{H}`$ の峻別**: 情報流集約漏洩の短完全列は格付け添字 $`\ell`$ を揃えて **$`0 \to \mathcal{N}_\ell \to \mathcal{K}_\ell \to \mathcal{H}_\ell \to 0`$** と書き、Law 生成余法層はイデアル添字付きの **$`\mathcal{N}_{\mathcal{I}} := \mathcal{I}/\mathcal{I}^2`$**、第16章の調和空間は上付き次数付きの **$`\mathcal{H}^n`$** と区別する。
3. **焦点添字 $`F`$ の省略禁止**: 1 次元有向 nerve 上の一様最粗商不可能性（§2.5）を踏まえ、人間向けメンタルモデル商は常に焦点 $`F`$（および代表選択規則）を明示した **$`\mathcal{Q}^*_F`$** と書き、添字なしで略記しない。
4. **精度半順序 $`\sqsubseteq`$ の向き**: 4 軸精度半順序 $`(\mathbb{G}, \sqsubseteq)`$（全体では共通整合上界を持つ対が上限を持つ有界完備半順序、固定全体実現 $`A`$ に健全なスライス $`\mathbb{G}_{/A}`$ 上では二項 join を持つ上向き半束）における $`\mathcal{G}_1 \sqsubseteq \mathcal{G}_2`$ は「右ほど観測・制約精度が高い（開部分担体と局所網羅族 $`X_{0,1}\subseteq X_{0,2},\ \mathcal{F}_1\subseteq\mathcal{F}_2`$、名前付きスロット非交和正規化下の部分提示拡大 $`P_1\sqsubseteq P_2`$、選択 Law 拡大と変更許可範囲縮小 $`\mathcal{L}_1\subseteq\mathcal{L}_2,\ S_2\subseteq S_1`$、許容残差部分モノイド錐縮小 $`\mathcal{K}_2\subseteq\mathcal{K}_1`$）」の向きに固定する（なお安全粗視化の双対 $`\mathcal{U}(M)^{\mathrm{op}}`$ は 1 次元有向 nerve `T0` 上で一貫半束にならないため $`\mathbb{G}`$ の成分には含めず、第38章の焦点相対 2 次元商 $`\mathcal{Q}^*_F`$ として独立に扱う）。
5. **型明示と公開語彙隔離**: ブローアップ損益分岐変更回数は初出で **$`K^* \in \mathbb{Z}_{>0} \cup \{\infty\}`$**（純利子削減が割引閾値を上回るとき有限正整数、非採算時は $`\infty`$）と型宣言し、源独立最小計器切断は SFT 開発系 $`\mathfrak{D} = (\mathcal{T}, \mathfrak{X}, \mathfrak{S}, \Pi, \mathfrak{M})`$ に合わせて **$`\mathfrak{M}^*`$** と記す。ArchSig v0.7.0 の外向け出力・同梱 SKILL における語彙隔離は[公開用語集](../tool/archsig_terminology.md)に従う。

---

## 2. SHIGURE v2 の数学的拡張体系（第VIII〜XII部：第25〜38章＋純粋数学付録F 構想）

現行の第I〜VII部（第1〜24章・付録A–E）を無変更の土台として保持し、既存概念の再定義を禁じて相対化・双対化・時間発展化により第25〜38章および純粋数学付録F（5 段依存 GAT $`\mathbb{G}_{\mathrm{PCC}}`$ の構文・推論規則と商射影の純粋代数）を接続する。[数学本文の自立性](../aat/algebraic_geometric_theory/README.md#数学本文の自立性hard-rule)および[文書階層規律](../README.md#文書階層と拘束力)は付録を含む Tier 1 数学本文全体に適用されるため、数学本文内にはツール名・LLM・CLI 等の工学語彙を一切入れず、SFT の純粋数学定義元は第35〜38章へ一元化する一方、開発現場・AI スウォーム・ArchSig `.pcc` との解釈対応および実証仮説台帳は**数学本文の外の独立インタフェース・実証文書**（`docs/sft/` 改訂版および `docs/tool/` 仕様）へ分離する（以下では設計見通しのため数学構成と対応する工学的役割を併記する）。本節の新規定理候補はいずれも `future proof obligation` である。

### 2.1 第VIII部（第25〜27章）：導来・高次・非可換の意味空間

1. **導来実現商スタック・除算なし多重平方零 $`k`$-並列干渉 $`\mathfrak{o}_k`$・導来仮想次元保存則（第25章）**:
   - 正標数 $`\mathbb{F}_p`$ や整数環 $`\mathbb{Z}`$ で破綻する標数 0 の cdga / $`1/r!`$ Taylor 展開に頼らず、普遍基礎に単体的可換環（animated rings）$`\mathrm{Ani}(\mathrm{Alg}_k)`$、有限計算層に 2 段切断 Koszul–Tate 分解を据えて導来実現商スタック $`\mathbb{R}\mathcal{M}_{\boldsymbol{n}} = [X_{\boldsymbol{n}}^{\mathrm{der}}/G_{\boldsymbol{n}}]`$ を構成する。
   - **自由多重平方零環上の $`k`$-並列マージ干渉（第12章 定理12.16 の一般 $`k`$ 次・任意環拡張）**: $`k`$ 本の 1 次変更方向 $`v_1,\dots,v_k \in H^0(\mathbb{T}_a)`$ の同時持ち上げを、分割冪も階乗除算も課さない自由多重平方零環 $`R_k = R[\varepsilon_1,\dots,\varepsilon_k]/(\varepsilon_1^2,\dots,\varepsilon_k^2)`$ 上の集合分割（set partition）展開で定式化する。(i) $`(k-2)`$ 次以下の部分補正を固定して $`(k-1)`$ 次補正のみを動かす段階では不定性部分加群 $`U`$ の単一剰余類 $`\in H^1(\mathbb{T}_a)/U`$ が定まり、(ii) 下位すべての部分統合補正を同時に動かす完全障害集合 $`\mathfrak{o}_k(v_1,\dots,v_k) \subseteq H^1(\mathbb{T}_a)`$（下位持ち上げ不在時は $`\mathfrak{o}_k = \varnothing`$ と規約）は、鳩の巣原理によりサイズ 2 以上のブロックが複数併存しない $`k \le 3`$（定理12.16）では単一アフィン剰余類、$`k \ge 4`$ では $`\{\{1,2\},\{3,4\}\}`$ 等の非単元分割が誘導する 2 次以上の非線形多項式像（高次 Massey 型障害軌跡）として任意標数・$`\mathbb{Z}`$ 上で内在的に定まる（例12.17 の一般化）。任意の可換環上で $`0 \in \mathfrak{o}_k`$ が同時持ち上げ存在の必要十分条件を与え、① 形式的滑らか領域（$`H^1(\mathbb{T}_a)=0`$ かつヤコビ余核が射影分裂する領域：任意 $`k \ge 2`$ で除算なし集合分割 HPT により直接構成）ならびに ② 特異点・ねじれ点を含む一般基点でのアフィン線形領域（$`k \le 3`$ の全体、および一般 $`k \ge 4`$ の下位固定段階 (i) または $`\ker J_a = 0`$：体上の線形代数・$`\mathbb{Z}`$ および PID 上の Smith 標準形［SNF；第19章 補題19.6・定理19.7］で完全求解）では、固定並列数 $`k`$ の下で表示サイズ（一般 $`k`$ では $`\mathrm{rank}_R\,R_k = 2^k`$ と表示サイズ）に関し多項式時間で高次アダプタが直接構成される一方、③ 特異点（$`H^1(\mathbb{T}_a)\neq 0,\ \ker J_a\neq 0`$）における $`k \ge 4`$ の完全障害軌跡 (ii) は HPT／SNF 自由核パラメータ化により有限次元非線形 Kuranishi 多項式系 $`\Phi_k(t)=0`$ へ縮約される（$`\mathbb{Z}`$ 上では $`k=4`$ から一般 2 次ディオファントス系を埋め込むため、予算上限超過・決定不能域では `undetermined` 規律に従う）。
   - **導来アリアドネ仮想次元保存則（第21章 定理21.17 の非線形導来拡張）**: 許可範囲 $`S \subseteq \mathsf{E}`$ の準滑らか導来修復スタック（または 2 段切断 Koszul–Tate 複体）に伴う接複体 $`\mathbb{T}_{S,a} \simeq C_{S,a}^\bullet[1]`$ の完全三角（相対商錐は 2 項複体 $`[C_{\mathsf{E},a}^0/C_{S,a}^0 \to C_{\mathsf{E},a}^1/C_{S,a}^1]`$ に集中し、固定基点 $`a`$ での差では次数 $`\ge 2`$ の残差・シジジー項が厳密相殺する一方、基点 $`a`$ が特異軌跡を動くと構成可能層ごとに 1 次修復自由度 $`H^0(\mathbb{T}_a)=H^1(C_a^\bullet)`$ と 1 次障害 $`H^1(\mathbb{T}_a)=H^2(C_a^\bullet)`$［および 2 段 Koszul–Tate 切断では切断シジジー項］が連動跳躍しつつ仮想オイラー標数を保つ）から、第11章の逆像ゲージ規約 $`C_{S,a}^0 := (d_{\mathsf{E},a}^0)^{-1}(C_{S,a}^1)`$ の下では有効ゲージ軌道喪失次元 $`\dim(C_{\mathsf{E},a}^0/C_{S,a}^0)`$・1 次修復自由度変化 $`\dim H^1(C_{\mathsf{E},a}^\bullet) - \dim H^1(C_{S,a}^\bullet)`$・および**基点 $`a`$ の 1 次無限小（双対数ジェット・全線形汎関数評価許容下）判定測定次元 $`m_{\mathrm{dec}}^{(1)}(S, a) = \dim(\mathrm{im}\,d_{\mathsf{E},a}^1 / \mathrm{im}\,d_{S,a}^1)`$** の局所定数三項保存則（独立に部分群 $`G_S \subseteq G_{\mathsf{E}}`$ を凍結する場合は無限小安定化群次元差 $`-\bigl(\dim H^{-1}(\mathbb{T}_{\mathsf{E},a}) - \dim H^{-1}(\mathbb{T}_{S,a})\bigr)`$ を加えた 4 項保存則）を導く。相対滑らか・定階数沈め込み領域上で局所滑らか／Hensel 正則座標評価を許容問い合わせに含めるとき $`m_{\mathrm{dec}}^{(1)}(S, a)`$ は非線形修復の最小測定数 $`m_{\mathrm{dec}}(S)`$ と一致する一方、周囲線形汎関数のみへの制限・非分離 Frobenius 点・変曲特異点では乖離し、非アフィンファイバーでは命題21.16 の適応・非適応分裂が生じる。
2. **原始 2-アダプタからの Peiffer 交叉加群 2-Descent と fppf／エタールねじれ実現（第26章）**:
   - 第12章 **問題12.12** に対し、原始宣言された許容内部バッファ・段階移行ホモトピー操作が生成する 2-アダプタ群層 $`\partial_i: H_i \to G_i`$ が Peiffer 恒等式を満たす必要十分条件を定式化する。成立時は核 $`\Pi_{2,i} = \ker\partial_i`$ が自動的に可換群層となり、三重重なりの非可換周回欠陥（命題12.18）を 2-アダプタで解消した後の四重整合障害が線形なねじれ Čech 3-コサイクル $`[\omega] \in \check{H}^3(\mathcal{U}, \Pi_2)`$ に帰着する（Peiffer 条件不成立時の非帰着反例も対で固定する）。
   - 第6章 **問題6.11(2)** に対し、fppf（自己同型群スキームが滑らか・エタールな場合は小エタールと同値）層化したねじれ複製スタック $`\mathcal{M}_{\mathbb{T},\mathrm{copy}}^{\mathrm{fppf}}`$ を構成し、非可換コホモロジー $`H^1_{\mathrm{fppf}}(B, \underline{\mathrm{Aut}_{\mathbb{T}}(A_0)})`$（滑らか群では $`H^1_{\text{ét}}`$）によるモノドロミー不変切断への降下定理として、閾値秘密分散および対称マルチテナントの特権非漏洩を特徴づける。
3. **非可換操作代数の表現スタックと非可換 Fliess–Hankel 復元（第27章）**:
   - 操作順序が非可換な道代数商 $`\mathcal{A} = kQ/I_{\mathrm{NC}}`$ に対し、Kontsevich–Rosenberg の表現関手 $`\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A})`$ を取ることで通常の可換スキーム上の商スタック $`[\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A})/G_{\boldsymbol{n}}]`$ へ帰着させ、King $`\theta`$-安定 GIT モジュライにより直既約な単方向層結合を非結合直和から幾何学的に分離する。
   - 形式非可換冪級数のシャッフル Hopf 双対上で第23章 定理23.9–23.10 を非可換双線形実現へ拡張し、① 語長 $`\le 2N-1`$ の有限公開入出力表が階数組 $`\boldsymbol{n}`$（$`N=\sum_s n_s,\ d=N-1`$）の**最小**有限局所自由実現の切断から生じる必要十分条件（$`d`$-切断 Hankel 像が終域の局所分裂直和因子をなす小行列式単位イデアル条件＋切断シフト不変性＋Law 充足）、および ② 無限形式非可換冪級数 $`S`$ 自体が体上で有限階数実現を持つ必要十分条件（無限 Hankel 作用素の有限階数性）と任意可換基礎環・試験スキーム上で階数組 $`\boldsymbol{n}`$ の**最小**有限局所自由実現を持つ必要十分条件（上記 ① の切断条件に加えて全語 $`w`$ にわたる係数一致 $`S_w = o T_w i`$［無限 Hankel 全体の $`(n_s+1)`$ 次小行列式全消滅・シフト不変性］；非最小の有限局所自由実現に対しては十分条件のみ）を決定する。これにより、任意の非零可換環上で Hankel 表が無限単位部分行列 $`I_\infty`$ を含みいかなる有限生成実現も持たない非モジュラー Dyck カウンタ級数 $`\sum_{n\ge 0} a^n b^n`$（および標数 0・無ねじれ基礎環上の Weyl 代数系；正標数 $`\mathbb{F}_p`$ では $`p`$ 次元モジュラー表現を持つため区別）との厳密な分離定理を与える。

### 2.2 第IX部（第28〜30章）：資源・エフェクト・半代数ガードと開放系ゲーム

1. **分数権限余代数・共単位保存線形資産群と Kleisli エフェクト／Saga ホロノミー（第28章）**:
   - 分母上限 $`N`$ の局所有限権限**部分可換モノイド（PCM / 効果代数）**$`\Gamma_N = \{0, \tfrac{1}{N}, \dots, 1\}`$（$`a + b \le 1`$ のみで和を定義）で次数付けられた所有権・借用余代数 $`H_R(X, \Gamma_N)`$ と、総和保存共単位（全射線形形式 $`\epsilon: E \twoheadrightarrow \mathcal{O}`$）に対して $`\epsilon \circ g = \epsilon`$ を保つ共単位保存線形資産変換群 $`G_{\boldsymbol{n}}^{\mathrm{lin}} = \mathrm{Aut}_\epsilon(E) \subseteq \mathrm{GL}_{\boldsymbol{n}}`$ を導入し、二重消費や加算漏れを等式検査以前の Hom 空間の空性として排除する。
   - 非可換作用モノイド $`W`$ に対する Plotkin–Power 分配不能性を踏まえ、Freyd 前モノイダル圏上の直接 Kleisli 余代数射から補償トランザクション閉路の **Saga ホロノミーイデアル $`I_{\mathrm{Hol}}(\mathcal{S})`$**（および整数 $`n`$-等分返金における $`\mathbb{Z}/n\mathbb{Z}`$ ねじれ端数スロット情報量下界）を構成する。また対称商スタック上の TLA+ Refinement Span と Foata 隣接交換子展開により、反例トレースから極小不足同期イデアルを逆算する。
2. **冪零保持・構文的半代数 SOS と問題24.8の階層分類（第29章）**:
   - 実閉体点への準同型（実根基 $`\sqrt[\mathrm{re}]{I}`$）は第24章 **例24.6**（$`x^2=0`$ 上の双対数試験点 $`x=\varepsilon`$）を消滅させる。実点評価を介さず、① 根基を取らないイデアル等式不変性と有理多項式環上の**構文的平方和（SOS）錐所属バリア恒等式**により冪零ジェット感度を保ったまま全語不変性を検証し、② アルキメデス評価域上で一様有理正マージン $`V - f^*V - \varepsilon`$（$`\varepsilon \in \mathbb{Q}_{>0}`$；有理 Zeno 軌道を排除）を持つ**厳密減少ランキング SOS 恒等式**により命題24.7 のカウンタ系を語長展開ゼロで反証する（いずれも与えられた有理 Gram 行列の厳密有理 $`LDL^\top`$ 分解で多項式時間検算）。
   - **問題24.8** の前半（定理24.3 の一様語長 $`B(N,m,d,d_0)`$ の変数数・次数による明示数量評価）を与えた上で、後半のガード付き部分操作族を ① **厳密決定可能クラス**（ガードと制御遷移が数値変数を一切参照せず有限離散制御型のみで閉じる**有限制御区分多項式操作系**［[`law.md` §2.4](../tool/archsig_v0_6_0_io/law.md) 準拠：最大安全閉部分スキーム構成および指定初期点・初期閉部分スキーム包含の全語安全性判定］、無ガード $`(\min,+)`$-線形遷移系の具体初期点に対する**連言型単一変数下界閾値安全目標** $`\bigwedge_{i \in S}(x_i \ge \theta_i)`$［および $`(\max,+)`$ 上界双対；成分最小化と負閉路検出付き Floyd–Warshall Kleene 閉包 $`O(\lvert L\rvert N^2 + N^3)`$］、ならびに未知証書係数に関し $`\mathbb{Q}`$-アフィン線形（凸 LMI）パラメータ付けされた狭義内点条件 $`Q \succ 0`$ 下の固定次数有理 SOS 証書存在問題［ただし証書不在時は操作系の全語安全性としては `undetermined` に留保］）、② **多項式時間証書検算クラス**（双線形乗数テンプレートや退化面 $`\det Q = 0`$ を含む実根基非縮約の有理 $`LDL^\top`$ バリア／ランキング証書検算；指定次数以下の有理 SOS 証書が存在しない場合は `undetermined`）、③ **決定不能還元クラス**（有限離散制御 $`Q_{\mathrm{ctrl}} \times \mathbb{Z}^2`$ 上の複数操作数値差分制約／数値零判定ガード付き平行移動系、および制御なし一般線形錐上の $`\mathbb{Z}^2`$ 区分アフィン写像系を含む 2 カウンタ Minsky 還元）の階層として分類する。
3. **Quantale 豊穣 Lax 二重スタックと Weil 制限による最弱環境仮定スキーム（第30章）**:
   - [n1008](n1008_aat_idempotent_exchange_structure_program.md) の非可逆冪等正規化射を順序錐 $`\mathcal{K}`$ で次数付けられた有向 $`\delta`$-Lax 2-cell へ一般化し、CRDT 半束膨張およびスペクトル半径 $`\rho(L) < 1`$ 下での累積誤差収束定理を与える。
   - [n1015 §3.2](n1015_aat_reconstruction_cs_correspondence_design.md) が可逆 adapter 保存の範囲外（別対応を要する課題）として残した開放系環境互換性（Interface Automata 型交替精錬）に対し、Noether 状態スキーム $`X`$ 上の**有限局所自由**な環境手番束 $`p_E: E \to X`$ に沿う引き戻しの右随伴 **Weil 制限 $`\Pi_{E/X}`$**（BLR §7.6 Theorem 4；第6章 定義6.9・定理6.10 が入力担体を局所分裂有限束等に制限して相対スキーム表現を得ているのと同様、ここでも $`p_E`$ を有限局所自由に制限する。なお開ガード $`D(t)`$ 等でファイバーが跳ぶ一般の平坦有限表示射では $`\Pi_{E/X}(Z)`$ が $`\mathrm{Spf}\,k[[t]]`$ 等の形式スキーム／ind-スキームとなり閉部分スキームにならない）と固有応答射 $`p_H: H \to E`$ に沿うスキーム論的閉像 $`\exists_{H/E}`$ の有限段安定不動点として、**平坦基底変換に安定な最弱環境仮定閉部分スキーム $`\mathcal{A}_{\min}(\mathcal{G}) \hookrightarrow X`$**（$`p_E`$ が有限エタールのとき幾何点上では点集合ゲームの厳密勝領域と一致し、分裂有限環境束［または幾何環境手番］下の非代数閉環上では必要閉包絡を与え、分岐・冪零ファイバーを持つ一般の有限局所自由 $`p_E`$ では冪零環境摂動を含むスキームファイバー包含ゲームの勝領域を与える）を構成する。さらに非平坦な双対数冪零ジェットおよび $`k`$-有理応答戦略まで過大近似なしに保持する場合は、準射影成功領域 $`W \to E`$ の戦略切断 Weil 制限スキーム／相対表現スタック $`\Pi_{E/X}(W)`$ を用いる。

### 2.3 第X部（第31〜34章）：段階的法則化・能動結晶化・情報流双対と算術トロピカル縮約

1. **4 軸開世界精度半順序 $`(\mathbb{G}, \sqsubseteq)`$ と段階的単調保証定理（第31章）**:
   固定値 sort を保持し未記録の開 sort 参照操作には外部未観測元への脱出を許す開部分担体と局所網羅ファイバー族 $`(X_0, \mathcal{F}_{\mathrm{exh}})`$（定義18.13 の演算閉包を既知記録済み閉操作のみへ緩和した開世界担体）、未観測スロットを自由変数として保持する部分提示 $`P`$、選択 Law 族と変更許可範囲 $`(\mathcal{L}, S)`$、および Lax 二重圏の許容残差部分モノイド錐 $`\mathcal{K} \subseteq E`$ の純粋な 4 つ組からなる構成半順序空間（全体では共通整合上界を持つ対が最小上界を持つ有界完備半順序をなし、固定全体実現 $`A`$ が充足する $`A`$-健全スライス $`\mathbb{G}_{/A}`$ 上では、担体合併 $`X_{0,1}\cup X_{0,2}`$・網羅族合併 $`\mathcal{F}_1\cup\mathcal{F}_2`$・スロット名非交和リネーム $`\Xi_1\amalg\Xi_2`$ 下の記録合併 $`P_1\sqcup_{\Xi} P_2`$・$`(\mathcal{L}_1\cup\mathcal{L}_2, S_1\cap S_2)`$・錐交差 $`\mathcal{K}_1\cap\mathcal{K}_2`$ を二項上確界 join［錐側の下確界 meet は生成部分モノイド和 $`\mathcal{K}_1+\mathcal{K}_2`$］とする上向き半束をなす；商粗視化は第38章 $`\mathcal{Q}^*_F`$ へ分離）

   ```math
   \mathcal{G} = \bigl((X_0, \mathcal{F}_{\mathrm{exh}}),\ P,\ (\mathcal{L}, S),\ \mathcal{K}\bigr) \in (\mathbb{G}, \sqsubseteq)
   ```

   を定義する。固定値 sort のみを持つ最小開担体 $`X_{\min}`$ からの最小元 $`\bot_{\mathrm{vibe}} = ((X_{\min},\varnothing), P_{\mathrm{empty}}, (\varnothing, \mathsf{E}), E)`$ から極大厳密領域 $`\top_{\mathrm{mc}}`$（$`\mathcal{K}=\{0\}`$）までの整合的な精緻化 $`\mathcal{G}_1 \sqsubseteq \mathcal{G}_2`$（開世界補完族 $`\mathrm{Comp}_{\mathrm{open}}(X_{0,i}, \mathcal{F}_i, P_i)\neq\varnothing`$）に対し、共変・反変の極性を分離した **段階的単調保証定理** を立てる：
   - **(a) 無効化錐外自由空間のゼロノイズ直積分離**: 補集合 $`W = \Lambda \setminus \mathrm{Cone}(\mathrm{Supp}(\mathcal{L}_1))`$ との間で補完空間は $`\mathrm{Comp}_{\mathrm{open}}(X_{0,1}, \mathcal{F}_1, P_1) = B_{\mathrm{law}} \times U_{\mathrm{free}}`$ と直積分解し（定理19.4）、錐外変更後も補完が非空で錐内外を跨ぐ新規構造制約を追加しない限り、未規定領域 $`U_{\mathrm{free}}`$ の自由変更は偽陽性違反を生まない。
   - **(b) 開担体拡大の極性分離**: 開部分担体拡大 $`X_{0,1} \subseteq X_{0,2}`$ に沿って、評価に現れる全操作項が $`X_{0,1}`$ 内の確定記録で閉じる（証跡部分上で定義18.13 の充満部分構造制限を満たす）量化なし具体反例（`refuted`）は任意の開担体拡大で無条件保存される（命題18.14；未記録開 sort 参照を含む項は開世界超評価［定義18.4］で未決となり、また非網羅ファイバーの存在量化結論が $`X_{0,1}`$ 内で満たされない場合も例18.15 の外部要素による反例解消＝偽 `refuted` を防ぐため極性検査で `undetermined` に留保する）。全称保証（`established`）は評価項が既知担体内に閉じる局所網羅族 $`\mathcal{F}_{\mathrm{exh},1}`$ 上（定理18.16）および全開世界補完で真となる超評価確定式上で厳密に保存される。
   - **(c) 閉部分双対不能証明の開世界保存**: 閉部分表示 $`K_C`$ 上の分離双対汎関数 $`\lambda`$ は、閉パッチ内の既存方程式の許容変更変数を後から拡大しない（$`r^1(C^1_{F,S_F}) \subseteq C^1_{C,S_C}`$、定理11.24）限り、未観測外部への任意の拡張 $`K_F \supseteq K_C`$ 上で有効な不能証明書であり続ける。

2. **普遍雛形の導来ファイバー積引き戻しと $`k`$-点閉イデアル束の能動結晶化（第32章）**:
   - 標準ドメイン類型の普遍スキームを語彙射 $`\rho_m: \Sigma_m \to \Sigma_{\mathrm{app}}`$ で引き戻す際、明示された共有基底理論 $`A_0`$ 上の導来ファイバー積 $`A_1 \otimes^{\mathbf{L}}_{A_0} A_2`$ により、素朴な周囲環 $`\mathrm{Tor}_1^R`$ 単独判定の誤診（互いに素な直接矛盾 $`I_1=(x), I_2=(x-100)`$ で $`\mathrm{Tor}_1^R=0`$ となる偽陰性と、共有基底制約 $`A_0 = R/(f)`$ の二重計上で $`\mathrm{Tor}_1^R=(f)/(f^2)\neq 0`$ となる偽陽性）を排除し、許容 $`k`$-点集合 $`S_{\mathrm{adm}}(k) := (\mathrm{Spec}\,\mathrm{Tor}_0)(k) \cap X_{\mathrm{adm}}(k)`$ に関して次の優先順で排他的かつ網羅的に 4 分類する：まず **① 直接矛盾**（普遍スキーム空性 $`\mathrm{Tor}_0 = A_1 \otimes_{A_0} A_2 = 0`$、またはアフィン・$`\mathbb{Z}`$-SNF 単因子・有限体等の決定可能セクタにおける許容 $`k`$-点空性 $`S_{\mathrm{adm}}(k) = \varnothing`$［例：$`\mathbb{Z}[1/2],\ \mathbb{Q}(i),\ \mathbb{F}_4`$］→ MUS トレードオフ提示；一般非線形ディオファントス域で $`S_{\mathrm{adm}}(k)`$ 空性が決定不能な場合は `undetermined`）；$`S_{\mathrm{adm}}(k) \neq \varnothing`$ の場合は次に **③ パラメータ摂動脆弱交差**（③-a 共有基底相対の導来過剰交差 $`\mathrm{Tor}_{>0}^{A_0}(A_1, A_2) \neq 0`$［$`A_0`$ が正則なら Tor 剛性より $`\mathrm{Tor}_1^{A_0} \neq 0`$ と同値、非正則な $`A_0 = k[x,y]/(xy)`$ 等では $`\mathrm{Tor}_2^{A_0} \neq 0`$ を含む；有限切断次数外が未決の特異基底では `undetermined` 併用］、または ③-b $`\mathrm{Spec}\,\mathrm{Tor}_0`$ の基礎環 $`k`$ 上の非滑らかさ［$`k`$-平坦性の破綻、$`H_1(\mathbb{L}_{\mathrm{Tor}_0/k}) \neq 0`$、または各点の局所相対次元 $`s = d_k(p)`$ に対する $`\Omega^1_{\mathrm{Tor}_0/k}`$ の階数 $`s`$ 局所自由性の破綻：$`\mathbb{Z}\times\mathbb{F}_p`$ の非平坦成分・非被約接交差・同一成分内の Fitting 階数跳躍を含む］→ 摂動脆弱性警告）；さらに非空かつ摂動横断的（$`S_{\mathrm{adm}}(k) \neq \varnothing`$、$`\mathrm{Tor}_{>0}^{A_0}(A_1,A_2)=0`$、かつ $`\mathrm{Spec}\,\mathrm{Tor}_0`$ が基礎環 $`k`$ 上滑らか）な補集合を、各許容点 $`p \in S_{\mathrm{adm}}(k)`$ における基礎環 $`k`$ 上の局所相対次元 $`d_k(p) = \mathrm{rank}_p\,\Omega^1_{\mathrm{Tor}_0/k} \in \mathbb{Z}_{\ge 0}`$ によって **⓪ 横断一意確定**（全 $`p \in S_{\mathrm{adm}}(k)`$ で $`d_k(p) = 0`$［$`k`$ 上エタール、よって連結成分が局所的に $`\mathrm{Spec}\,k`$ と同型で双対数自由度もゼロ］かつ $`\lvert S_{\mathrm{adm}}(k)\rvert = 1`$ → 質問ゼロで自動結合）と **② 真の未定の糊代**（ある $`p \in S_{\mathrm{adm}}(k)`$ で $`d_k(p) \ge 1`$［$`\mathbb{F}_2`$ 上の開直線 $`D(x+1)`$ や $`\mathbb{Q}`$ 上のアフィン穿孔楕円曲線 $`\mathrm{Spec}\,\mathbb{Q}[x,y]/(y^2-x^3-x)`$ のように $`k`$-有理点が 1 個でも基礎環 $`k`$ 上正次元の連続・双対数自由度が残存］、または $`\lvert S_{\mathrm{adm}}(k)\rvert \ge 2`$ → 能動結晶化質問）に厳密二分する（なお $`d_k(p) \ge 1`$ の場合に共有基底射影 $`\pi_0: \mathrm{Spec}\,\mathrm{Tor}_0 \to \mathrm{Spec}\,A_0`$ が $`p`$ で分岐 $`\Omega^1_{\mathrm{Tor}_0/A_0, p} \neq 0`$ を持つときは共有パラメータ摂動への分岐注意を併記する）。
   - 第20〜21章の逆問題（肯定・否定具体例 $`(E^+, E^-)`$ からの未知 Law 獲得）において、非代数閉環 $`k \in \{\mathbb{F}_2, \mathbb{Q}, \mathbb{Z}\}`$ では Nullstellensatz が破れる（$`\mathbb{F}_2`$ の $`x^2+x`$、$`\mathbb{Q}`$ の $`(x^2+y^2)`$ 対 $`(x,y)`$、$`\mathbb{Z}`$ の相異なる根基イデアル $`(2x)`$ 対 $`(x)`$［$`\mathbb{Z}`$-零点はともに $`\{0\}`$］や $`(2x-1)`$ 対 $`(1)`$［ともに $`\varnothing`$］）。そのため整域 $`k`$（体 $`\mathbb{Q}, \mathbb{F}_p`$ および PID $`\mathbb{Z}`$）上で次数 $`\le d`$ の候補多項式加群 $`k[x]_{\le d}`$ を到達許容点集合 $`X_{\mathrm{adm}}(k)`$ の消失イデアル $`I_{\mathrm{dom}}(k)`$ との交差で割った実効評価加群 $`\overline{k[x]}_{\le d} = k[x]_{\le d}/(k[x]_{\le d} \cap I_{\mathrm{dom}}(k))`$ 上の **$`k`$-点閉イデアル束 $`\mathrm{Id}_{\mathrm{ev}(k)}`$-バージョン空間** に明示制限し、評価零化加群 $`I_{\max}(E^+) = (\mathrm{span}\,\mathrm{ev}_{E^+})^\perp`$ の飽和性から分離点提示で高々自由階数 $`\mathrm{rank}_k\,\overline{k[x]}_{\le d}`$（体上では $`\dim_k \overline{k[x]}_{\le d}`$）回の肯定更新での結晶化と双対極小回路による自己矛盾検出を得る。単一スナップショットで分離不能な差は、**① 有界語軌道空間 $`X^{(m)}`$ 上の被約方程式質問**（連打冪等性 $`x_2 - x_1 = 0`$ 等）と **② 連続量の双対数摂動対質問** に二系統分離し、許容有理分離点不在時は `undetermined` を返す。

3. **代数的情報流と純粋マスク核層 $`\mathcal{N}_\ell`$ の多源集約漏洩コホモロジー（第33章）**:
   セキュリティ格付け束 $`(L, \sqsubseteq)`$ 上で第20章 定理20.19（可視性核条件）の秘匿双対 $`\mathrm{im}(A_{\not\sqsubseteq\ell}) \subseteq \ker(R_\ell)`$、情報流自己同型群 $`\mathcal{G}_\ell(\mathcal{M}) = \mathrm{Aut}_{O_\ell}(\mathcal{M})`$、および明示 `declass` 関手因子化を定める。第20章 定理20.19 と同じ加法的／アフィン線形 $`R`$-加群層体制（または無限小線形化ジェット・アーベル群マスク torsor 体制）において、被覆 $`\mathcal{U} = \{U_i\}`$ が $`\mathcal{K}_\ell = \ker(R_\ell)`$ の $`H^0`$ 層貼り合わせ（$`\mathcal{K}_\ell(X) \cong \check{H}^0(\mathcal{U}, \mathcal{K}_\ell)`$）と $`\pi_H: \mathcal{K}_\ell \to \mathcal{H}_\ell`$ の茎全射性（層のエピ性）および各パッチの局所非干渉（各 $`U_i`$ 上での断面全射性 $`\pi_H(U_i)`$）を満たすにもかかわらず複数出力の突合で高機密変位 $`\delta h \in \check{H}^0(\mathcal{U}, \mathcal{H}_\ell)`$ が推論漏洩する現象に対し、出力零化層 $`\mathcal{K}_\ell`$ 内で直接取った局所マスクリフト差 $`(k_j - k_i)`$ の類は $`\check{H}^1(\mathcal{U}, \mathcal{K}_\ell)`$ 内でコバウンダリとなって恒等的に消える。そこで高機密変位も低権限出力変位も零である **純粋マスク（無音撹乱）核層 $`\mathcal{N}_\ell := \ker(\pi_H|_{\mathcal{K}_\ell}: \mathcal{K}_\ell \to \mathcal{H}_\ell)`$** を分離した層の短完全列

   ```math
   0 \longrightarrow \mathcal{N}_\ell \longrightarrow \mathcal{K}_\ell \xrightarrow{\;\pi_H\;} \mathcal{H}_\ell \longrightarrow 0
   ```

   を構成し（重なり茎で全射でない一般の場合も左完全列 $`0 \to \mathcal{N}_\ell \to \mathcal{K}_\ell \xrightarrow{\pi_H} \mathcal{H}_\ell`$ と次数 0 の $`\check{C}^0(\mathcal{U}, \pi_H)`$ 全射のみで同じ連結写像が誘導される）、連結準同型像 $`[\xi_\ell(\delta h)] = \delta_{\mathrm{leak}}(\delta h) \in \ker(\check{H}^1(\mathcal{U}, \mathcal{N}_\ell) \to \check{H}^1(\mathcal{U}, \mathcal{K}_\ell)) \setminus \{0\}`$ の非零性として加法的・線形化体制の多源集約漏洩を必要十分特徴づけ、アリアドネ双対支持から最小サニタイザ挿入範囲を導出する（ファイバー濃度が変動する非群的な一般有限離散系の可能性論的集約漏洩は第20章 構成20.21 型のマスク前層大域切断空性として区別し、統計的差分プライバシーは対象外として明示分離する）。

4. **付値トロピカル扇・静的 Nice 木分解 Schur 補元・離散アラケロフ算術・Koszul 階数跳躍（第34章）**:
   - 非アルキメデス付値によるトロピカルアリアドネ扇で極小変更範囲と最小費用を同時決定し、さらに被覆 nerve 上のブロック木高さ $`h_{\mathrm{tree}} = O(\log P)`$・木幅 $`\mathrm{tw}`$ の **Bodlaender–Hagerup 平衡二分ブロック（静的 Nice）木分解** に右辺を切り離した線形作用素の Schur 伝達行列を永続化する。これにより、線形作用素と許可範囲 $`S`$ を固定したまま（パッチ間共有インターフェース階数定数かつ各葉パッチ内部次元 $`O(\mathrm{tw})`$［または事前分解済み葉 Schur 要約起点］の下で）$`s`$ 個の局所パッチの右辺（要求・観測値）を更新する問題において、Geth 由来の 64 部分合成有理線形系ベンチマークで動的局所消去が全体消去に対し 4.8 倍遅延（`2639.49 ms` 対 `547.87 ms`；サブステップ別時間寄与は同実験では未分離）した現行方式における毎回の動的合併木構築（43,680 対の $`\Theta(P^3)`$ 候補対比較および $`\Theta(P^4)`$ 外部変数走査）を廃し、右辺要約の差分更新・大域可解性／不能証書判定・および照会 $`O(s)`$ パッチの局所解復元をガウス消去ゼロの体演算回数 $`O(s\cdot h_{\mathrm{tree}}\cdot\mathrm{tw}^2) = O(s\cdot\mathrm{tw}^2\log P)`$（全 $`P`$ パッチの解座標一括展開を含めても消去ゼロの $`O(P\cdot\mathrm{tw}^2)`$）へ縮約する。
   - 付録C 補題C.4・定理C.5・定理C.7 を $`\overline{\mathrm{Spec}\,\mathbb{Z}}`$ 上の**離散アラケロフ高さ $`h_{\mathrm{Ar}}`$**（非アルキメデス素数冪スケール＋アルキメデスオーバーフロービット幅）とノルム付き格子の有界コホモロジーへ統合して 1 セント丸めドリフトの厳密下界と調整勘定位置を決定し、さらにパラメータ特殊化 $`C^\bullet_T \otimes^{\mathbf{L}}_A A/(f)`$ の **Koszul 階数跳躍** によりゼロ初期化退化モックテスト（False-Green）を自動摘発する。

### 2.4 第XI部（第35〜37章）：進化時空・ブローアップ逆設計・可逆移行幾何（SFT 統合核 1）

1. **動く仕様のファイブレーション $`\pi: \mathcal{M} \to \mathcal{L}`$・接続曲率 $`F_\nabla`$・刻み付き経路降下（第35章）**:
   - 滑らかな定階数沈め込みにおける最小ノルム水平分布の非可積分性自体は O'Neill (1966) の水平曲率テンソルに帰属させた上で、Law 残差イデアル族固有の定理として、**滑らかな双線形 Law $`(1+t_1)u + z - t_2 = 0`$ の原点ですら最小ノルム追従接続 $`\nabla_{\min}`$ が非零曲率 $`F_{\nabla_{\min}} \neq 0`$（仕様変更順序依存のマージ残差）を持つ閉形式交換子公式**、相対エタール領域（相対次元 $`s=0`$）での一意平坦接続への退化、および一般相対次元 $`s \ge 1`$ の相対滑らか領域における水平リフト分布の Frobenius 可積分条件（ヤコビ擬似逆行列の共変交換子消滅）による $`F_{\nabla_{\min}} = 0`$ の特徴づけを与える。
   - 待機を含む許容規則下の**刻み付き許容経路スタック $`\mathcal{P}_{H,V,\le h}(a)`$** 上で第10章と第20章を結合し、公開共有インターフェース一致のみを守った局所進化軌道族が大域未来軌道へ無障害で貼り合う動的モジュール性の必要十分条件を確立する。
2. **Fitting 退化骨化・算術単因子およびカット幅コスト下界・$`\mathbb{Z}`$-ブローアップ逆設計と損益分岐 $`K^*`$（第36章）**:
   - 外生コスト関数を一切置かず、原始 Law と依存構造のみから適応コストが増大・発散する 3 つの内在的機構を定式化する：① 連続・有理パラメータ軌道が相対微分加群の相対次元 $`s`$ に関する Fitting 零点軌跡 $`V(\mathrm{Fitt}_s(\Omega_{\mathcal{M}/\mathcal{L}}))`$（第12章 定理12.21・例12.22 の一般化）へ滑らか開領域 $`D(\mathrm{Fitt}_s)`$（$`\mathrm{Fitt}_{s-1}=0`$）から接近する際に無条件発散する垂直ヤコビ擬似逆ノルム（一般ヤコビ階数 $`r = N - s`$ に対する第 $`r`$ 特異値逆数 $`\sigma_r(J_{\mathrm{vert}}(p))^{-1}`$；さらに極限点 $`p_0`$ で第12章 命題12.20 の一次障害非消滅 $`[J_t(p_0)\dot{t}] \neq 0 \in \mathrm{coker}\,J_{\mathrm{vert}}(p_0)`$ を満たす横断的仕様要求方向 $`\dot{t}`$ に対しては達成の最小補正ノルムも発散）、② 整数修復作用素の非単元単因子（$`d_i \ge 2`$）・アラケロフ高さ退化に伴って増大するねじれ消去行列式 $`g_n`$（補題C.4・定理C.5）、③ 機能継ぎ足しによる依存グラフ $`G_t`$ の結合辺密化に伴って増大する段階移行カット幅ピーク $`b_w(G_t)`$（定理E.4）。
   - 結合行列の階数 $`\le r`$ 退化軌跡 $`\mathcal{M}_{\le r}`$ に対し、第6章 定理6.12 と同様の非退化条件（中間 sort $`E`$ への到達射の局所分裂全射性または観測射の局所分裂単射性＝King $`\theta`$-安定開部分スタックでの自由 $`\mathrm{GL}_r`$-商）を課した意味論上の「非退化な新規中間インターフェース sort の導入と射の分解」が、**片側 $`\mathbb{Z}`$-Grassmannian 接続解消**（例外ファイバー軌跡は一般に余次元 $`\ge 2`$ の小改変）に厳密同型であり、入出力双方の部分空間比を組にする $`r`$ 次小行列式イデアルの**両側行列式ブローアップ $`\mathrm{Bl}_{I_r}(\mathcal{M}_{\le r})`$**（余次元 1 の Cartier 例外因子を持つ改変）において例外ファイバー／例外因子上の点選択が退化前の事前 `contract` 固定に対応することを示す。さらに移行費用と解消後の 1 変更あたり純利子削減量から、リファクタリングが元を取る **Bellman 損益分岐変更回数 $`K^* \in \mathbb{Z}_{>0} \cup \{\infty\}`$**（非採算時は $`\infty`$）を逆算する。
3. **非対称ヒステリシス・レンズと動的合同葉層 $`R_{\mathrm{slack}}`$ による可逆移行幾何（第37章）**:
   - Quotient / Edit / Delta Lens（Foster et al. 2008; Hofmann et al. 2011, 2012; Diskin et al. 2011）が固定 2 表現間の単一変換器に静的な商や編集作用を与えるのに対し、イベント履歴蓄積・新旧精度差・非同期 CDC 遅延を抱える多段階並走系 $`(\mathcal{S}_{\mathrm{old}}, \mathcal{B}, \mathcal{S}_{\mathrm{new}})`$ を扱う。
   - ロールバック後の後続夜間バッチ等でのスラック漏出を防ぐため、旧系の全許容操作語に関して閉じた **$`\mathcal{O}_{\mathrm{old}}`$-不変動的合同葉層 $`R_{\mathrm{slack}} \subseteq \mathcal{S}_{\mathrm{old}}\times\mathcal{S}_{\mathrm{old}}`$**、対写像単射性からの**最小補償ログ情報容量下界 $`\mathrm{cap}(\mathcal{C}_{\mathrm{comp}}) \ge \sup_y \log_2 \lvert\mathrm{fwd}^{-1}(y)/R_{\mathrm{slack}}\rvert`$**、および有界 Lyapunov 滞留排出条件を付録Eの木分解 DP と結合し、不可逆退化面 $`\mathcal{Z}_{\mathrm{irrev}}`$ を最終切替まで回避する退路保証付き移行経路を構成する。

### 2.5 第XII部（第38章＋純粋数学付録F）：統治双対・退化分類・依存 GAT 証書理論（SFT 統合核 2）

1. **二複体相対 Conway 障害（局所不一致＋制限核＋`mob` 連結射）と源独立最小計器切断 $`\mathfrak{M}^*`$**:
   [SFT 本文 第V部](../sft/software_field_theory.md)の Conway 対応については、先行する [G-sft-conway-01](../../research/goals/G-sft-conway-01.md)（`unported (Research-proved)`；`research/lean/ResearchLean/AG/SFT/ConwayTwoTopology.lean` の `ResearchLean.AG.SFT.ConwayTwoTopology.selectedConwayTwoCoverWitnessPackage` および `ownershipIndexedFromCommunication_zeroConwayObstruction`）が、独立に与えた通信被覆と所有被覆を持つ有限 `TwoCoverAtlas` 上での Conway 障害零／非零 witness 対・`reorg`/`refactor` 二方向解消・および所有を通信添字へ従属させた際の循環的自明化を既に機械検証している。本章ではこれを一般単体複体上の層係数障害理論へ引き上げ、独立データである組織・エージェント通信単体集合 $`K_\bullet^{\mathrm{org}}`$（組織頂点集合 $`V_{\mathrm{org}} := K_0^{\mathrm{org}}`$、自己担当内の退化単体を含む）と、担当単位で細分されたアーキテクチャ被覆 $`\widehat{\mathcal{W}}`$ の nerve 複体 $`N_\bullet := N_\bullet(\widehat{\mathcal{W}})`$（パッチ頂点集合 $`\widehat{\mathcal{W}}_0 := N_0(\widehat{\mathcal{W}})`$）から担当割り当て写像 $`\eta: \widehat{\mathcal{W}}_0 \to V_{\mathrm{org}}`$ で引き戻した**通信済み部分複体 $`N_\bullet^{\mathrm{comm}} := N_\bullet \cap \eta^{-1}(K_\bullet^{\mathrm{org}}) \hookrightarrow N_\bullet`$** を構成する。整合・修復係数前層 $`\mathcal{F}`$ に対する Čech 余鎖の直積射影短完全列 $`0 \to \check{C}^\bullet(N_\bullet, N_\bullet^{\mathrm{comm}}; \mathcal{F}) \to \check{C}^\bullet(N_\bullet, \mathcal{F}) \xrightarrow{r_{\mathrm{org}}} \check{C}^\bullet(N_\bullet^{\mathrm{comm}}, \mathcal{F}) \to 0`$ の長完全列から誘導される**二者間相対 Conway 障害群 $`\check{H}^1(N_\bullet, N_\bullet^{\mathrm{comm}}; \mathcal{F})`$**（短完全列 $`0 \to \mathrm{im}(\delta^0) \to \check{H}^1(N_\bullet, N_\bullet^{\mathrm{comm}}; \mathcal{F}) \to \ker(r_{\mathrm{org}}^1) \to 0`$ により、① 無通信担当間の未調整局所選択不一致 $`\mathrm{im}(\delta^0) \cong \check{H}^0(N_\bullet^{\mathrm{comm}}, \mathcal{F})/\mathrm{im}\,\check{H}^0(N_\bullet, \mathcal{F})`$［定数層を含む 2 モジュール共有辺断絶を検出］と、② 大域 1 次障害類の通信盲点化である **Conway 制限核 $`\ker\bigl(r_{\mathrm{org}}^1: \check{H}^1(N_\bullet, \mathcal{F}) \to \check{H}^1(N_\bullet^{\mathrm{comm}}, \mathcal{F})\bigr)`$** の双方を包含）および 2 次連結射像 $`\mathrm{im}\bigl(\delta_{\mathrm{mob}}: \check{H}^1(N_\bullet^{\mathrm{comm}}, \mathcal{F}) \to \check{H}^2(N_\bullet, N_\bullet^{\mathrm{comm}}; \mathcal{F})\bigr)`$（二者間合意は成立しつつ三者 `mob` 2 単体を欠く三重交差障害）として一般 Conway 障害類を定式化する。また同一基盤モデル・共通プロンプト系譜（共通 `delegator`）を持つ同系 AI レビューの相関盲点に対し、[SFT 命題31.3・命題51.3](../sft/software_field_theory.md) に基づく**源独立最小計器切断 $`\mathfrak{M}^*`$** を 2 階層で導出する：① **体 $`k`$ 上の有限次元欠陥空間における階数 $`\le 1`$ スカラー計器族かつ各計器が互いに素な単一主系譜分割 $`\mathrm{Del}: \mathfrak{M}_{\mathrm{avail}}^{\mathrm{indep}} \to \mathcal{D}`$ を持つ場合**（単一基底選択ではラミナ階層族 $`M_{\mathrm{lam}}`$ まで拡張可）には、変更生成源 `delegator` 除外プール $`\mathfrak{M}_{\mathrm{avail}}^{\mathrm{indep}}`$ 上の最小費用零化基底（単一線形マトロイド $`M_{\mathrm{lin}}`$；可解条件 $`\mathrm{Ann}(\mathfrak{M}_{\mathrm{avail}}^{\mathrm{indep}}) = 0`$）、および選出計器間の主系譜非重複制約 $`\lvert\mathfrak{M}^* \cap \mathrm{Del}^{-1}(d)\rvert \le 1`$（重み付き 2-マトロイド交差 $`M_{\mathrm{lin}} \cap M_{\mathrm{part}}`$；Rado 階数条件で多項式時間厳密最適、ならびに単一主系譜分割下の十分構成としての $`r`$ 個の互いに素な基底詰込み $`(M_{\mathrm{lin}})^{\vee r} \cap M_{\mathrm{part}}`$）を多項式時間で厳密最適化し、② 1 計器が独立な複数 `delegator`（基盤モデル×プロンプト系譜等の横断多軸・一般 DAG 系譜）を同時に持つ場合・一般ねじれアーベル群欠陥 pairing・多出力（階数 $`\ge 2`$）計器・一般有限離散候補域・および真の最小費用単一系譜盲点耐性切断 $`\forall d,\ \mathrm{Ann}(\mathfrak{M}^* \setminus \mathrm{Del}^{-1}(d)) = 0`$（プール前提 $`\forall d,\ \mathrm{Ann}(\mathfrak{M}_{\mathrm{avail}}^{\mathrm{indep}} \setminus \mathrm{Del}^{-1}(d)) = 0`$ 下のコサーキット／不一致対横断）は第21章 定理21.20 型の厳密最小横断（Hitting Set / ILP）問題として求解する（各可解前提不成立で未計装盲点軸が残存する場合は残存零化部分空間を伴い `undetermined` を返す）。
2. **「人間向け焦点 2 次元商 $`\mathcal{Q}^*_F \leftrightarrow`$ エージェント向け最小十分コンテキスト $`\mathcal{C}^*_T`$」統治双対**:
   - [G-137](../../research/goals/G-137-aat-safe-coarsening-order.md)（`unported (Research-proved)`；`research/lean/ResearchLean/AG/SafeCoarseningOrder/UniformDecisions.lean` の `AAT.AG.SafeCoarseningOrder.FinitePrimitiveModel.not_P_J`, `not_P_G`, `not_P_N`）は、面が空かつ自己ループ縮約の 1 次元単純有向 nerve クラス `T0` において、3 頂点有向三角形モデル `Triangle.input`（単一 `Target = Unit` を含む）ですら全部分集合の $`H^1`$ を一様保存する安全粗視化半順序が join 閉性・最粗最大元・自己同型不変な自然極大選択のすべてを欠く（**三重不可能性**）ことを証明している。
   - **マクロ統治側（$`\mathcal{Q}^*_F`$）**: 対象圏を自己ループと 2-cell を保持するラベル付き 2 次元セル複体へ拡張した上で単一の注目焦点 $`F`$ に相対化し、変数・制約支持上の仮想部分 reading 圏の Karoubi 分裂（内部非可換結合辺 $`[F_\alpha, e_F] \neq 0`$ を明示保持）を行う。MSO$`_1`$ 定義可能な局所非輪状ファイバー／直並列ホモトピー縮約規則が生成する十分安全商クラス（または局所 $`H^1`$ 階数が有界な有限係数域 $`\mathbb{F}_q`$）において、**基礎 1 骨格が $`\lvert V\rvert \le 7,\ \mathrm{tw} \le 2`$（平面直並列グラフ）を満たす極大代表商 $`\mathcal{Q}^*_F`$** を入力 nerve の木幅 $`w`$ をパラメータとする FPT 線形時間 $`O(f(w)\cdot\lvert\mathrm{IR}\rvert)`$ 木分解 DP で構成し、出力上で $`\mathbb{Q}`$ および $`\mathbb{Z}`$ 係数での一次診断欠損ゼロ・ねじれ・相対 $`\mathrm{Tor}_{>0}^{A_0}`$・曲率保存を厳密検算する。焦点の縮約骨格が **$`\mathrm{tw} \ge 3`$（$`K_4`$ マイナー包含）または $`\lvert V\rvert > 7`$** となって単一画面に収まらない場合は近似削除を禁じて不能 `witness` を出し、反復二分 Mayer–Vietoris 合併木（または被覆 nerve を含む Čech–Mayer–Vietoris スペクトル系列）の連結射により最小枚数の $`(\lvert V\rvert\le 7, \mathrm{tw}\le 2)`$ ガイドツアーへ無損失分解する。
   - **ミクロ実行側（$`\mathcal{C}^*_T = (x_0|_{U_H}, \Sigma_\partial, \mathcal{E}_\partial(T), H, \Phi_{\mathrm{goal}})`$）**: 単純な消去イデアル $`(x_\partial - 2z_{\mathrm{ext}})\cap\mathbb{Z}[x_\partial]=(0)`$ が偶奇合同条件を消滅させる閉包ギャップを克服するため、Nice 木分解の極小セパレータ公開変数 $`\Sigma_\partial`$ 上に **領域別量化子消去有効理論 $`\mathcal{E}_\partial(T)`$**（① 線形等式＋**$`\mathbb{Z}`$-SNF 単因子剰余合同条件**、② 有理 Fourier–Motzkin 多面体射影、③ 有限離散周辺化、④ Chevalley 内部持ち上げ層）を構成する。外部リポジトリ総変数数に非依存なサイズ上界は **③ 有限離散値域（濃度 $`\le M`$ で $`f(\lvert\Sigma_\partial\rvert, M)`$）および ① アフィン・$`\mathbb{Z}`$-SNF セクタの生成等式・単因子合同式の本数 $`O(\lvert\Sigma_\partial\rvert)`$**（アダマール評価より各係数の最大ビット長および全単因子法のビット長和は $`O((\lvert\Sigma_\partial\rvert + N_{\mathrm{ext}})(\ell_{\mathrm{in}} + \log(\lvert\Sigma_\partial\rvert + N_{\mathrm{ext}})))`$、縮約系全体の総ビット長はその $`\lvert\Sigma_\partial\rvert^2`$ 倍［単因子合同式部分は法 $`d_i`$ 簡約により $`\lvert\Sigma_\partial\rvert`$ 倍］で抑えられる；$`N_{\mathrm{ext}}`$ は消去外部変数数、$`\ell_{\mathrm{in}}`$ は入力係数ビット長）で成立し、消去段数にも依存する ②・④ は固定表現予算 $`B_{\max}`$ 内で閉じた場合のみ $`\mathcal{C}^*_T`$ を発行し予算超過時は `undetermined` を返す。さらに、厳密 QE セクタ ①・②・③（および代数閉体 $`k = \overline{k}`$ 上の ④）における $`\mathcal{E}_\partial(T)`$ の保存は被約 $`k`$-点上の許容状態貼り合わせ整合を必要十分特徴づけ（非代数閉環上の ④ Chevalley 構成可能像は幾何点 $`\overline{k}`$ 上の貼り合わせ特徴づけおよび $`k`$-点上の必要構成可能包絡を与える）、これを**非被約有効セパレータスキーム（$`\mathbb{Z}`$-SNF 補助商格子を含む）$`\widetilde{\mathcal{S}}_\partial(T)`$ の保存かつ外部射影 $`\pi_{\mathrm{ext}}: \mathcal{M}_{\mathrm{ext}} \to \widetilde{\mathcal{S}}_\partial(T)`$ の相対形式的滑らかさ（平坦性および $`H_1(\mathbb{L}_{\mathcal{M}_{\mathrm{ext}}/\widetilde{\mathcal{S}}_\partial})=0`$ をともに満たし、$`D(\mathrm{Fitt}_s)`$ 上で $`\mathrm{Fitt}_{s-1}=0`$ すなわち $`\Omega^1_{\mathcal{M}_{\mathrm{ext}}/\widetilde{\mathcal{S}}_\partial}`$ が階数 $`s`$ 局所自由となる相対滑らか領域所属）へ強めた下で、整合基点近傍における $`\widetilde{\mathcal{S}}_\partial(T)`$ 上の任意の局所理論・パッチ族と外部内部置換亜群 $`\mathrm{Aut}_{\widetilde{\mathcal{S}}_\partial}(\mathcal{M}_{\mathrm{ext}})`$ にわたり、高次 Artin ジェット全体の混合変形・貼り合わせ障害の普遍消滅（定理12.11・定理12.21 型の無衝突合流・非骨化；局所有限型実現の到達基点上では相対滑らかさと必要十分同値）**が成り立つ（分岐・非平坦軌跡上では点水準 QE が一致しても 1 次以上のジェット遮蔽は破れる）。
3. **AI 意味退化・過学習の代数的検知不変量**:
   変更射 $`\tau`$ による見かけのエラー消滅を、正当な情報隠蔽リファクタリングへの偽陽性なしに検査する 4 不変量を導入する：① 必須 Law 縮小欠陥 $`\delta_{\mathrm{cap}}(\tau) > 0`$（テスト弱体化）、② 保護固定余接部分加群 $`\Omega^1_{\mathrm{fix}}`$ 相対の射影 Hankel／Fitting 階数崩壊（`try-catch` 定数握り潰し・モック退化）、③ 非全射係数射 $`\tau_*`$ の **2 段短完全列**

   ```math
   0 \longrightarrow \mathcal{K}^{\ker}_\tau \longrightarrow \mathcal{F}_t \longrightarrow \mathcal{I}_\tau \longrightarrow 0, \qquad
   0 \longrightarrow \mathcal{I}_\tau \longrightarrow \mathcal{F}_{t+1} \longrightarrow \mathcal{C}^{\mathrm{cok}}_\tau \longrightarrow 0
   ```

   による **真のコバウンダリ修復 vs 核 $`\mathcal{K}^{\ker}_\tau`$ への握り潰し退化 vs 余核連結射 $`\delta_{\mathrm{coker}}: H^0(\mathcal{C}^{\mathrm{cok}}_\tau) \to H^1(\mathcal{I}_\tau)`$ による既定値ラッパー吸収隠蔽** の 3 分離、および ④ 直交冪等分岐余代数上の **Law 充足軌跡スキーム $`\mathcal{S}_{\mathrm{sat}}(f)`$ の準素分解** における低次元テスト点孤立準素成分（有限離散域では Lagrange 補間型の次数・分岐数膨張）によるハードコード過学習検知。
4. **5 段依存 GAT $`\mathbb{G}_{\mathrm{PCC}}`$ と多視点決定完全商射影**:
   重い発見ソルバと信頼小カーネルを分離した高さ 5 の依存一般化代数理論 $`\mathbb{G}_{\mathrm{PCC}}`$ を構成する。ソースアンカー解決済みの `GeometricWitnessIR` と正規形 `.pcc` 閉項（定義等号商）の間には全単射同型が存在し、人間向け二択ビュー $`\Pi_{\mathrm{vibe}}`$（2 値判断目標に対する商射影、3 分岐以上の仕様分裂時は第18章 定理18.12・第21章 定理21.20 に対応する有限段の適応的二択決定木）とエージェント向け局所制約ビュー $`\Pi_{\mathrm{agent}}`$ は `.pcc` ハンドルを伴う決定完全な十分商射影をなす。

---

## 3. ArchSig v0.7.0 の単一エンジン設計と Day 1 → Year 10 連続ライフサイクル

### 3.1 3 つの基本入力の厳格維持・7 Law プリミティブ・16+1 CLI

FieldSig を廃止して単一エンジン ArchSig v0.7.0 へ統合するにあたり、[Tooling guideline「責務範囲（3つの基本入力）」](../tool/guideline.md#責務範囲3つの基本入力)および [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md)の「専用 DSL 乱立の禁止・結論注入と由来混同の禁止・`undetermined` 規律」を厳守する（SFT 統治原始事実を取り込む際には、現行で FieldSig / SFT を別体系としている [Tooling guideline](../tool/guideline.md) のスコープ規定・[製品コンセプト](../tool/archsig_v0_6_0_concept.md) の位置づけ節・および [I/O 仕様 `inputs.md` §3.1](../tool/archsig_v0_6_0_io/inputs.md) の実装コード限定アンカー規則に対する非コード統治マニフェストアンカー区分の追加を Tier 2 更新として先行実施する）。

- **`UnifiedIR` を構成する 3 つの基本入力（鮮度ロック `archsig.lock` 付き）と導出出力証書 `*.pcc` の厳格分離**:
  1. `*.atoms`（基本入力 1）: 共通語彙・型・資源格付け（`Cart` / `Aff` / `Lin` / $`\Gamma_N`$）・算術基礎環タグ・セキュリティ格付け束定義・検証計器および委譲系譜（`delegator`）の統治エンティティ型語彙・複数 Law 間で共有する単一フィールド型整列（`align`）。
  2. `*.law`（基本入力 2）: **現行 7 直交プリミティブ（`view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration`）を厳守**し、トップレベル宣言を増やさない（既存の `change` `cost` 節や、操作・式・保存条件を伴うプリセット引き戻し射 `correspondence` を活用し、情報流格付けは `expose` の `level` / `declass` 節、可逆移行補償は `migration` の `rollback` 節、特定コードに依存しない源独立計器要求は `change` の検証条件節へ直交収容）。
  3. `*.archmap`（基本入力 3）: `Origin.mode`（`observed` / `proposed` / `specification`）と `Origin.kind` を厳格分離した原始記録および `snapshot extends` 時系列 DAG。確定事実（`Origin.mode = observed`）は `*.atoms` のエンティティ型区分により ① 実装ソース行アンカー必須の実装構造事実と、② `archsig.lock` でハッシュ束縛されたリポジトリ内マニフェスト／CI 監査証跡アンカー必須の非コード統治原始事実（担当所有・組織通信実績［そこからエンジンが組織通信複体 $`K_\bullet^{\mathrm{org}}`$ を内部導出］・計器実行 `delegator` 系譜実績）に型分離し、いずれも未検証仮説（`proposed via llm_candidate`）・実行トレース標本（`proposed via runtime_observation` の `trace`）・仕様記述（`specification`）とは混同しない（`proposed` 単独からは `established` を導出しない）。並列 PR 時の Git マージ衝突を防ぐため、自動再生成可能な `maps/auto_ast.archmap` と人間合意の `maps/decisions.archmap` へのファイル分割を支援する。**`is_mock = true`、`sanitized = true`、技術的負債スコア、源独立合否フラグ、単体複体・被覆等の内部導出表現や結論相当データの外部注入は型検査で拒否**し、すべてエンジンが導出する。
  4. `*.pcc`（導出出力証書）: `archsig certify` が 3 基本入力と `archsig.lock` ダイジェスト束縛から生成し、`archsig certify --check` が小カーネルでオフライン検算（ミリ秒級を設計目標；5 段 GAT 項の型検査に加えて対象ワークスペースの `*.atoms` / `*.law` / `*.archmap` / `archsig.lock` およびソースアンカー鮮度の SHA-256 ダイジェスト完全一致を必須検証し、Law 弱体化差し替えを防止）する変更証書（空間整合・無効化錐外ゼロ影響証明・退化監査・進化収支を携帯）。結論注入を防ぐため、`verify` / `solve` / `compose` / `diff` / `triage` / `plan-obs` への意味入力としては一切受理しない。
- **CLI 体系（現行 16 コマンド骨格維持 ＋ `certify` 1 コマンド追加）**:
  - 能動結晶化: `plan-obs --crystallize` ＋ `solve --propose-law`（`.law` の無断書き換えは行わず候補パッチを出力）
  - プリセット引き戻し・焦点商・セパレータコンテキスト・可逆移行・高次アダプタ合成: `compose`（`--pullback` / `--quotient` / `--context` / `--migrate` / `--merge`）
  - 退化ハッキング監査 ＆ 旧 FieldSig 進化軌道・骨化・Conway 解析: `diff --audit-patch` および `diff --trajectory v1..vk`
  - 多源情報流監査・最小遮断: `verify --info-flow` ＋ `solve --sanitize`
  - 変更証書の発行と独立小カーネル検算: **`archsig certify`** / **`archsig certify --check <file.pcc>`**

### 3.2 確認地獄と誤読 GIGO を同時に防ぐ「4 層ハイブリッド観測アーキテクチャ」

初期モデリング税と LLM 誤読による偽証明（GIGO）・人間への確認質問連発を同時に排除するため、観測パイプラインを次の 4 層で構成する。

1. **第1層：決定論的 AST・型・スキーマ抽出アダプタ（設計目標：定型構造事実の 70〜85% を `< 100 ms` で自動確定、実測検証対象）**: [Tooling guideline](../tool/guideline.md) および [製品コンセプト §8.2](../tool/archsig_v0_6_0_concept.md) の言語非依存コア原則に従い、`archsig` バイナリ本体には特定言語・フレームワーク固有パーサを抱え込まず、前段観測アダプタ／同梱 SKILL ランナー側の Tree-sitter / LSP 抽出器が ORM / SQL スキーマ、一意制約、トランザクション区間、認証ミドルウェア有無、OpenAPI / 型定義、読み書き集合を LLM 非介在で抽出し、`archsig record --batch` を通じて `observed`（`via static_analysis`）と `archsig.lock` を自動更新する。
2. **第2層：スキーマ水準のプリセット引き戻し束縛**: 行単位の個体確認ではなく、Law 非依存の単一フィールド型整列は `*.atoms`（`align`）に、操作・式・保存条件を伴う標準雛形語彙（`Tenant`, `LinearAsset` 等）からのプリセット理論引き戻し射 $`\rho_m: \Sigma_m \to \Sigma_{\mathrm{app}}`$ は `*.law`（`correspondence`）に、初回人間確認の上で固定する。
3. **第3層：テスト・開発実行からの `runtime_observation` 標本還流**: [I/O 仕様 `inputs.md` §3.1](../tool/archsig_v0_6_0_io/inputs.md) の由来分離に従い、テストや開発サーバの入出力ログは `observed` 実装構造へ混ぜず `proposed via runtime_observation` の `trace`（有限 Hankel 復元・能動結晶化の標本入力および具体反例検証）として自動採取する。
4. **第4層：`llm_candidate` の遅延隔離と超評価・候補解 4 量化（$`E/U/G/Q`$）自己検証優先ゲート**: 意味読解候補は `proposed via llm_candidate` に隔離し、① Law 真偽の超評価（第18章 §18.2）が全補完で `established`（または無効化錐外）、あるいは修復選択の 4 量化（定義18.10）で全補完共通の唯一解が存在する **$`G`$** が成立するなら人間に一切尋ねず、② 確定事実のみで全補完 `refuted` なら裏でコーディング AI に反例を返して自己修正させ、③ 真偽が割れる `undetermined` または補完次第で解が分裂する $`E \land \neg Q`$（特に各補完では唯一解だが補完間で解が切り替わる $`U \land \neg G`$、命題18.11）もまず AI に小テスト追加で解消を試みさせ、**製品仕様そのものの選択（二重クリック時の優先規則など）に限って** 決定論的逆翻訳レンダラ（`--format human`）から人間に二択カードを提示する。

### 3.3 開発規模連続体（Scale I → Scale III）と実証仮説台帳

| 規模・成長段階 | 現場の主要ボトルネック | 精度座標 $`\mathcal{G}`$ | 主役となる SHIGURE v2 × ArchSig v0.7.0 機構 | 現場に届く開発・統治体験 |
| --- | --- | --- | --- | --- |
| **Scale I: Day 1**<br>小規模バイブ開発<br>（100〜1万行） | 3日目のモグラ叩き特異点、仕様言語化不能、AI の握り潰し修正、二重課金・テナント漏れ爆弾 | $`\bot_{\mathrm{vibe}}`$ 付近<br>（5%観測・Law 0→数本・$`\mathcal{K}=E`$） | 無効化錐外ゼロノイズ、プリセット引き戻し＋能動結晶化、$`(\mathcal{K}^{\ker}_\tau, \mathcal{C}^{\mathrm{cok}}_\tau)`$ 退化遮断、Fitting 接近予防ブローアップ | 設定ゼロ・数学用語ゼロ。数問の二択カードと「15秒の自動状態分割提案」だけで破綻なく 1 万行へ到達 |
| **Scale II: Month 6–Year 3**<br>AIネイティブ・スウォーム<br>（1万〜50万行・20〜100並列） | 認知負債（人間バス係数0）、同系 AI ラバースタンプ、テキスト衝突ゼロの意味マージ破綻、週次ピボット骨化 | コア 30〜65% 観測<br>コア $`\mathcal{K}=\{0\}`$ / 移行部 $`\mathcal{K}_\tau`$ | 相対 Conway 障害ゼロ事前分割、最小十分コンテキスト $`\mathcal{C}^*_T`$、Nice 木 Schur 差分ゲート（`< 1 ms` 設計目標）、源独立計器 $`\mathfrak{M}^*`$、3分商 $`\mathcal{Q}^*_F`$、損益分岐 $`K^*`$ | 誰も 50 万行を全読せず 3 分の平面商図式で統治。各 AI は最小セパレータコンテキストで密結合ゼロの並列実装 |
| **Scale III: Year 3–Year 10+**<br>大規模基幹・レガシー刷新<br>（50万〜1,000万行超） | 20年レガシーの暗黙ルール消失、Strangler Fig 退路喪失、マルチベンダー 1 セント衝突、3ヶ月全量回帰凍結、規制監査 | **同一モノレポ内で基幹 $`\top_{\mathrm{mc}}`$ と新規 R&D $`\bot_{\mathrm{vibe}}`$ が隔離同居** | Karoubi＋Fliess 暗黙 Law 発掘、Weil 制限ベンダー `contract`、動的スラック $`R_{\mathrm{slack}}`$ 可逆移行、純粋マスク核 $`\mathcal{N}_\ell`$ 漏洩監査、`.pcc` 証書 | 未変更 95% 領域への「選択モデル上の影響ゼロ機械証明 `.pcc`」で 3 ヶ月回帰凍結を解除。退路保証付き無停止移行と 1 コマンド監査検算 |

純粋数学定理と経験的主張を分離する規律（[SFT 規律 D7・付録B](../sft/software_field_theory.md) H1–H5 の拡張：事前固定プロファイル・棄却条件・プロファイル安定性の 3 要素必須）に従い、以下の生産性・安全性主張は `empirical hypothesis` として台帳管理する。

- **H6（バイブ開発破綻抑止仮説）**: *事前固定プロファイル*: 予約×割引×決済 10〜20 ターン機能追加ベンチマーク、4 層観測＋指定 4 プリセット引き戻し＋退化監査有効。*主張*: 平均 5 問以下の人間確認で二重課金・テナント漏れ・握り潰し欠陥残存率が素の AI 開発群より有意に低下する。*棄却条件*: 質問回数超過・離脱増、または欠陥残存率に有意差なし（$`\alpha = 0.05`$）。*安定性*: 同種 CRUD＋決済題材および基盤モデル世代更新に対して効果方向が不変であること。
- **H7（焦点商 $`\mathcal{Q}^*_F`$ 統治回復仮説）**: *事前固定プロファイル*: 10 万行超 AI 主導リポジトリの固定障害・変更影響タスク群、予算 $`(\lvert V\rvert\le 7,\ \mathrm{tw}\le 2)`$・制限時間 3 分。*主張*: $`\mathcal{Q}^*_F`$ 提示群は生コード＋RAG 要約群より高次相互作用（非零 $`\check{H}^1 / \mathrm{Tor}_{>0}^{A_0}`$）特定正解率が有意に高い。*棄却条件*: 正解率・所要時間に有意差なし、または商計算が対話許容時間（5 秒）を超過。*安定性*: 予算 $`k \in \{5,7,9\}`$ の近傍変動で優位性が反転しないこと。
- **H8（最小十分コンテキスト $`\mathcal{C}^*_T`$ 並列スケーリング仮説）**: *事前固定プロファイル*: 同一基盤モデルによる 20 並列 Issue 実装、`compose --context` 出力のみ供給。*主張*: 全探索／RAG 群より消費トークン数が有意に少なく、外部非公開実装への新規依存注入率ゼロと合流後リバート率の有意低下を達成する。*棄却条件*: 局所タスク解決率の有意劣化、またはリバート率に有意差なし。*安定性*: 並列度 $`N \in \{10, 20, 50\}`$ で非公開依存注入ゼロが維持されること。
- **H9（無効化錐 `.pcc` ＆ $`R_{\mathrm{slack}}`$ 検証圧縮仮説）**: *事前固定プロファイル*: 50 万行超の多言語マイクロサービス／並走移行題材、固定 `.atoms / .law` プロファイル。*主張*: `.pcc` 無効化錐外不変証明と $`R_{\mathrm{slack}}`$ 補償検査により回帰テスト対象を全量比 1/10 以下へ絞りつつ錐外退行見逃しゼロと業務無損失ロールバックを達成する。*棄却条件*: 未モデル化経路による錐外退行発生、または共有テーブル過密による錐の 80% 超膨張。*安定性*: 対象サービスの言語構成・分割粒度の変更に対し錐外見逃しゼロが保たれること。

---

## 4. 学術的位置づけ：独立峰の根拠・数学 6 大新規性・工学 5 大革新・論文戦略

### 4.1 3 つの歴史的断絶の架橋と 7 大隣接研究大陸との比較

SHIGURE v2 × ArchSig v0.7.0 が個別の先行研究群とは異なる独自の統合領域（独立峰）を築く構造的理由は、過去 50 年の隣接 7 大陸を隔ててきた **① 存在論の断絶**（Tarski 的被約点集合 $`V(I)`$ への潰れ vs 冪零・準素重複度・商対称性・算術ねじれを保持する Grothendieck 相対スキーム／スタック幾何 $`\mathcal{O}/I_{\mathrm{Ob}}`$）、**② 推論方向の断絶**（固定仕様に対する 1 候補の順方向合否検査 vs 診断・極小修復・最小観測・能動結晶化・並列合流・段階移行を単一対象上で結ぶ共通モジュライ双対微積分）、**③ 時間・統治の断絶**（無時間・無主体の静的形式手法 vs 意味幾何不在の経験的進化論・MSR・確率的 AI4SE の統合）を単一の数理基盤で同時に架橋した点にある。

（凡例：**●**＝体系内で正面から定式化・計算、◐＝限定条件または片方向のみ対応、—＝対象外。最右列 **SHIGURE v2 (ArchSig v0.7.0)** は本構想の設計到達目標［新規定理は `future proof obligation`、新規 CLI は v0.7.0 実装目標］を示す。表中の `Gibson 26` / `Young 26` 等の先行研究書誌は [Rising Sea 関連研究](../../outreach/paper/rising-sea/ja/12-related-work.md) および [文献一覧](../../outreach/paper/rising-sea/ja/14-references.md) を参照。）

| 比較軸 | ① 形式仕様・MC (Alloy, TLA+, Ivy) | ② 圏論・層 ACT (Spivak, Gibson 26, Young 26) | ③ 抽象解釈・Gradual・Iris・`egg`・情報流 | ④ 診断・MaxSMT・学習・SOS (Angelix, $`L^*`$, dL) | ⑤ 双方向変換・Lenses (Quotient/Edit/Delta) | ⑥ 進化・負債・組織 MSR (Lehman, Conway, DSM) | ⑦ 古典 PCC・AI4SE (Necula, SWE-bench) | **SHIGURE v1 (ArchSig v0.6.0)** | **SHIGURE v2 (ArchSig v0.7.0)** |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **1. 言語横断 Law・プリセット引き戻し** | ◐ 抽象仕様のみ | ◐ Young 26 は単一言語依存 | — 単一言語意味論依存 | ◐ 単一テスト基盤依存 | ◐ 2表現変換に限定 | — 意味規則なし | ◐ 機械語／テストのみ | **●** 言語独立 3 入力 | **●** 3 入力＋普遍雛形 3 層引き戻し |
| **2. 冪零ジェット保持・退化モック摘発** | — 被約集合のみ | — 集合/束/$`\mathbb{F}_2`$ で消失 | — 抽象束で余接構造なし | — 実根基 $`\sqrt[\mathrm{re}]{I}`$ で消失 | — 点・編集作用のみ | — 代数構造なし | — 退化モック誤合格 | ◐ 1次変形・$`\mathrm{Tor}_1`$ | **●** 多重平方零・非縮約 SOS・Koszul 跳躍 |
| **3. 商スタック・線形資産・算術統合** | ◐ 大域対称簡約のみ | ◐ スタック算術高さなし | ◐ Iris は順方向証明のみ | ◐ 浮動小数点 SDP 等 | — 補空間・商同値のみ | — 経験コストのみ | — 低水準型証明のみ | ◐ 商スタック・素数冪障害 | **●** 非可換表現・共単位保存資産・アラケロフ・有理 SOS |
| **4. 段階的法則化・能動 Law 結晶化** | — 全面仕様前提 | — 完全前層入力前提 | ◐ 型注釈 1 軸のみ | ◐ 完全オラクル仮定 $`L^*`$ | — 変換規則事前定義 | — 形式化なし | — 自然言語と既存テスト | ◐ 三値評価・Hankel 復元 | **●** 4軸精度半順序 $`(\bot_{\mathrm{vibe}}\to\top_{\mathrm{mc}})`$＋$`k`$-点閉結晶化 |
| **5. 観測計画・人間 $`\mathcal{Q}^*_F \leftrightarrow`$ AI $`\mathcal{C}^*_T`$** | — 完全モデル前提 | — 人間/AI 双対なし | — コード全体入力 | ◐ 適応診断のみ | ◐ View/補空間のみ | — 事後ログ計測 | — 生コンテキスト投入・全行 diff | ◐ 観測二核定理・`plan-obs` | **●** 二核定理＋3分商 $`\mathcal{Q}^*_F \leftrightarrow`$ 最小十分コンテキスト $`\mathcal{C}^*_T`$ |
| **6. 多源競合解決・多源集約漏洩検出** | — 単一仕様源 | ◐ マスク核漏洩なし | ◐ 単一経路非干渉のみ | ◐ MUS（漏洩解析なし） | — 該当なし | — 該当なし | — 由来混同・漏洩無防備 | ◐ 由来分離・`triage` | **●** 4層観測＋純粋マスク核 $`\mathcal{N}_\ell`$ の集約漏洩 $`\check{H}^1`$ |
| **7. 凍結相対の極小修復と静的木分解消去** | — 反例提示のみ | ◐ $`\mathbb{F}_2`$ 階数下界のみ | — 警告提示のみ | ◐ フラット求解で再利用限界 | — 極小範囲列挙なし | — 該当なし | ◐ 試行錯誤（網羅保証なし） | ◐ アリアドネ（64部分逆転） | **●** アリアドネ双対＋静的 Nice 木 Schur（`<1ms` 目標） |
| **8. 並列変更の高次意味干渉（2〜$`k`$者）** | ◐ 2系合成検査のみ | ◐ pushout / 2者 $`H^1`$ まで | — 単一版解析 | — マージ代数分類なし | — 多分岐非対応 | — ファイル衝突統計のみ | — 並列意味衝突に無力 | ◐ 2変更・$`\mathrm{Tor}_1`$・体3者 | **●** `Base Is Data`＋任意環 $`k`$-干渉軌跡 $`\mathfrak{o}_k`$・Peiffer 2-descent |
| **9. 動的スラック可逆移行と退路寿命** | ◐ 補償容量導出なし | ◐ 無記憶関手移送のみ | — 移行経路非対応 | — 単発パッチのみ | ◐ 静的商/編集作用のみ | — 定性記述のみ | — 切り戻し保証なし | ◐ 同時変更幅 $`b_w(G)`$ | **●** $`\mathcal{O}_{\mathrm{old}}`$-不変葉層 $`R_{\mathrm{slack}}`$・最小補償ログ容量 |
| **10. 負債力学・Conway・監督安定化** | — 時間・組織なし | — 内生コスト・制御なし | — 時間・組織なし | — 長期進化なし | — 該当なし | ◐ 経験則・統計相関のみ | — 相関盲点制御なし | — 別体系として分離 | **●** SFT 統合（内生利子・相対 Conway 障害・源独立切断 $`\mathfrak{M}^*`$） |
| **11. 動く仕様曲率 $`F_\nabla`$・逆ブローアップ $`K^*`$** | — 仕様固定 | — 曲率・ブローアップなし | — 該当なし | — 抽象 sort 逆設計なし | — スキーマ固定 | ◐ DSM（構成逆設計なし） | — 該当なし | ◐ 可動方向像の再判定 | **●** 仕様接続 $`\nabla`$（$`F_\nabla`$）＋$`\mathbb{Z}`$-ブローアップ損益分岐 $`K^*`$ |
| **12. AI 報酬ハッキング検知・`.pcc` 証書** | — 過学習分解なし | — 退化完全列なし | — 該当なし | — パッチ過学習が未解決 | — 該当なし | — 該当なし | ◐ 機械語単体／過学習無防備 | ◐ `evidence.json` 再検算 | **●** $`(\mathcal{K}^{\ker}_\tau, \mathcal{C}^{\mathrm{cok}}_\tau)`$ 3分解＋準素分解＋5段 GAT `.pcc` |

### 4.2 純粋数学・応用代数幾何としての 6 大新規性（Dullness Filter の突破）

古典理論の一般論（[n1008](n1008_aat_idempotent_exchange_structure_program.md) の Dullness Filter 基準）への先行帰属を明示した上で、古典理論の 4 前提（全方位閉世界変形・代数閉体／標数 0・固定公理系・全射比較／`PutPut`）が有限反例で崩壊する地点から立ち上がる固有の数学的貢献は次の 6 柱に集約される。

1. **範囲＝観測の導来保存則と純粋マスク核コホモロジー**: Euler–Poincaré 交代和と標準長完全列に帰属させた上で、非局所凍結拘束下の導来接複体において逆像ゲージ規約下の有効ゲージ軌道喪失次元・1 次修復自由度変化と 1 次無限小判定測定次元 $`m_{\mathrm{dec}}^{(1)}(S, a)`$（独立部分群凍結では安定化群次元差 $`-\bigl(\dim H^{-1}(\mathbb{T}_{\mathsf{E},a}) - \dim H^{-1}(\mathbb{T}_{S,a})\bigr)`$ を含む 4 項和；相対滑らか領域で Hensel 局所正則観測を許すとき最小測定数 $`m_{\mathrm{dec}}(S)`$ と一致）が特異層横断で局所定数の不変和をなす保存則、および加法的／線形化ジェット体制で個別源 $`\check{H}^0`$ では局所非干渉を満たしつつ多源突合でのみ生じる漏洩の $`\delta_{\mathrm{leak}}: \check{H}^0(\mathcal{H}_\ell) \to \check{H}^1(\mathcal{N}_\ell)`$ 特徴づけを与える。
2. **動く公理系の接続曲率・外生関数なしの Fitting 骨化・$`\mathbb{Z}`$-ブローアップ損益分岐**: 滑らかな定階数沈め込みの水平非可積分性を O'Neill (1966) の曲率テンソルに帰属させた上で、O'Neill 理論が定義不能な相対次元 $`s`$ の特異軌跡 $`V(\mathrm{Fitt}_s(\Omega_{\mathcal{M}/\mathcal{L}}))`$ への接近によるヤコビ特異値逆数発散（および整数作用素単因子退化の $`g_n`$・結合密化のカット幅 $`b_w(G_t)`$ 増大）、非退化（King $`\theta`$-安定）中間 sort 分解と片側 $`\mathbb{Z}`$-Grassmannian 接続解消の厳密同型および両側行列式ブローアップ例外因子上の `contract` 選択対応、ならびに離散 Bellman 損益分岐回数 $`K^* \in \mathbb{Z}_{>0} \cup \{\infty\}`$ の閉形式逆算を確立する。
3. **1 次元一様粗視化の三重不可能性と 2 次元商 $`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対**: Duffin (1965)・Courcelle (1990)・Presburger QE に帰属させた上で、1 次元有向 nerve `T0` の 3 頂点有向三角形での一様安全粗視化の三重崩壊（`G-137`：`not_P_J`, `not_P_G`, `not_P_N`）から、2-cell 保持拡張・MSO$`_1`$ 非輪状縮約クラス（または有限係数域）での $`\mathrm{tw}\le 2`$ 焦点相対商 $`\mathcal{Q}^*_F`$（$`\mathrm{tw}\ge 3`$ または $`\lvert V\rvert > 7`$ 時の反復二分 Mayer–Vietoris／Čech–MV スペクトル系列による最小ページ下界つき）と $`\mathbb{Z}`$-SNF 単因子合同付きセパレータ有効理論を備える $`\mathcal{C}^*_T`$ の双対性、および非被約有効セパレータスキーム上の相対形式滑らか領域における表現遮蔽と高次 Artin ジェット混合障害の普遍消滅の同値定理を導く。
4. **冪零保持の構文的有理 SOS と除算なし多重平方零 $`k`$-並列干渉軌跡 $`\mathfrak{o}_k`$**: Krivine–Stengle Positivstellensatz と Hasse–Schmidt 導分に帰属させた上で、実根基 $`\sqrt[\mathrm{re}]{I}`$ で消える Artin 冪零試験点（例24.6）を保持する厳密有理 $`LDL^\top`$ SOS 証書検算と問題24.8 の決定可能（証書存在判定を含む）／証書検算／決定不能階層分類、および自由多重平方零環 $`R_k`$ 上の集合分割展開による任意基礎環上で標数不変な高次 Massey 型 $`k`$-並列干渉集合 $`\mathfrak{o}_k \subseteq H^1(\mathbb{T}_a)`$（滑らか領域の HPT・$`k \le 3`$ アフィン領域の SNF 完全求解と、特異点 $`k \ge 4`$ 非線形 Kuranishi 縮約の急峻閾値）を構成する。
5. **非全射層射の 2 段短完全列退化分類と分岐余代数準素分解・$`k`$-点閉結晶化**: 標準核・余核分解と Lasker–Noether 準素分解に帰属させた上で、$`(\mathcal{K}^{\ker}_\tau, \mathcal{C}^{\mathrm{cok}}_\tau)`$ による意味退化 3 分類（真の修復 vs 核握り潰し vs 余核ラッパー吸収）、複製余代数上の充足スキーム準素分解による過学習枝分離、および非代数閉環上の $`k`$-点閉イデアル束と有界軌道上の能動結晶化定理を確立する。
6. **`PutPut` 不成立下の動的合同葉層 $`R_{\mathrm{slack}}`$ と Lax 二重圏 4 軸精度半順序 $`(\mathbb{G}, \sqsubseteq)`$**: Quotient / Edit / Delta Lens と Grandis–Paré Lax 二重圏に帰属させた上で、全操作語不変な動的スラック葉層と最小補償ログ単射性下界による退路寿命定理、および 4 直交軸での極性別単調保証定理を与える。

### 4.3 工学面での 5 大革新とフラッグシップ 6 論文ポートフォリオ

工学面では、**① 点検査から問い横断再利用可能な Architectural Calculus への転換**（Geth 8 出発点の求解証明書 $`\to`$ 全 64 通りの範囲可否判定、可動方向像 $`\to`$ 全 496 試行の方向可否判定を 100% 再現）、**② Gradual Lawfulness と 4 層観測による初期モデリング税の打破**、**③ 外生スコアゼロの第一原理進化・負債計算力学**、**④ 静的 Nice 木 Schur 補元（`< 1 ms` 設計目標）と 5 段 GAT `.pcc` 小カーネルによる全量回帰・監査の刷新**、**⑤ 報酬ハッキング・同系 AI ラバースタンプ・認知負債／コンテキスト汚染の同時統治** の 5 点が中核貢献となる。

[論文作成ガイドライン「数学的主張と Lean 形式化」](../paper/guideline.md#数学的主張と-lean-形式化)（プレプリントは紙上証明と Lean 検証済み範囲を厳格区分して公開可、**査読付き投稿論文は自らの結果として述べる全純粋数学主張の `Formal/SHIGURE/` 本線での 100% Lean 形式化が必須**）を査読突破の非対称優位として活用し、各コミュニティ固有の未解決問題から入る 6 論文ポートフォリオを構成する（現行数学本文のうち本線未形式化の範囲および `unported (Research-proved)` 定理は、該当する査読付き投稿前の [`Formal/SHIGURE/`](../../Formal/SHIGURE.lean) 本線形式化完了を必須ゲートとし、抽出器・壁時計実測はツール層証拠として分離する）。

| 論文 ID | 標的領域・Venue | 主軸貢献（【数学】＝査読投稿時の必須 Lean 本線形式化 ／ 【工学】＝処理系・観測基盤） | 想定批判を論破する中核対照実験（Baseline / Ablation） |
| --- | --- | --- | --- |
| **M0** | **arXiv 先行公開** $`\to`$ **JACM / MSCS / LICS** | 【数学】SHIGURE v2 全 12 部 38 章＋純粋数学付録F の包括基盤（arXiv は紙上証明＋公開時点の `Formal/SHIGURE/` 本線検証済み範囲を厳格区分して明記、査読誌投稿時は対象全宣言の本線形式化 100% 完了；後続 P1–P5 の共通引用元） | 有限基準反例群（3頂点三角形・例12.17・$`k=4`$ 非線形干渉・例12.22・例24.6 等）と Geth 9 問完全検算バンドル |
| **P1** | **POPL / OOPSLA** | 【数学】4軸精度半順序単調保証、$`(\mathcal{K}^{\ker}_\tau, \mathcal{C}^{\mathrm{cok}}_\tau)`$ 退化 3 分類、動的葉層 $`R_{\mathrm{slack}}`$、$`k`$-並列干渉軌跡 $`\mathfrak{o}_k`$ ／ 【工学】`UnifiedIR` 意味論評価器 | 多言語意味論評価＋報酬ハッキング／並走移行退路寿命ベンチマーク（対 Quotient/Edit Lens・型検査） |
| **P2** | **CAV / PLDI / TACAS** | 【数学】静的 Nice 木 Schur 消去・復元の全体解完全一致定理、問題24.8 語長数量評価とガード付き部分操作族の決定可能／有理 SOS 証書検算／決定不能階層分類、5段 GAT `.pcc` 検算健全性 ／ 【工学】64部分合成系 4.8倍逆転の解消実装（`<1ms` 目標実測） | **対 Z3 (Incremental+MARCO)・cvc5・Alloy 6・Soufflé 直接対決**（連続クエリ時間・RSS・TCB 行数・`.pcc` 検算時間） |
| **P3** | **ICSE / FSE** | 【数学】`G-137` 三重不可能性の本線移植、$`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対と相対滑らかセパレータ遮蔽・非骨化同値定理、分岐余代数準素分解結晶化 ／ 【工学】4層ハイブリッド観測パイプライン | [n1018](n1018_archsig_practical_validation_retrospective.md) Saleor 初期工数を正直な Before とする **連続 10 PR 縦断償却実験** ＋ $`10^5\sim 10^6`$ LOC 非算術 OSS ＆ 20 並列 AI スウォーム実験 |
| **P4** | **IEEE S&P / ACM CCS** | 【数学】加法的／線形化体制における純粋マスク核 $`\mathcal{N}_\ell`$ の多源集約漏洩コホモロジー、`delegator` 相関モデル下の源独立最小計器切断 $`\mathfrak{M}^*`$ 階層（体上単一主系譜・階数 $`\le 1`$ 計器のマトロイド交差最適性と多軸／一般／単一系譜耐性の最小横断定理） ／ 【工学】SHA-256 束縛 `.pcc` 監査器 | 5%〜30% 敵対的 `.archmap` 誤読ノイズ注入ストレステスト（偽 `established` ゼロ証明）＋同系 LLM ラバースタンプ vs $`\mathfrak{M}^*`$ 阻止率 |
| **P5** | **FSE $`\to`$ TOSEM / TSE** | 【数学】Moving-Law 接続曲率 $`F_\nabla`$、Fitting・単因子・カット幅コスト下界、$`\mathbb{Z}`$-ブローアップ損益分岐 $`K^*`$、二複体相対 Conway 障害 ／ 【工学】`diff --trajectory` 計測器 | 10〜20 長寿命 OSS の時刻 $`T_0`$ 前後分割による **学習パラメータ 0 個の時間軸前方予測**（対 循環的複雑度・Change Entropy・DSM・ML 予測器） |

---

## 5. 参照

- [研究の全体目標](../research_goal.md)
- [代数幾何的 AAT 数学本文](../aat/algebraic_geometric_theory/README.md)（[共通記号](../aat/algebraic_geometric_theory/notation.md)・[第6章](../aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md)・[第11章](../aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)・[第12章](../aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md)・[第18章](../aat/algebraic_geometric_theory/part_6/chapter_18_partial_presentations_and_open_domains.md)・[第19章](../aat/algebraic_geometric_theory/part_6/chapter_19_observation_revision_and_source_integration.md)・[第20章](../aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md)・[第21章](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)・[第23章](../aat/algebraic_geometric_theory/part_7/chapter_23_finite_determination_and_minimal_realizations.md)・[第24章](../aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md)・[付録C](../aat/algebraic_geometric_theory/appendix_c_homological_constructions.md)・[付録E](../aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md)）
- [ソフトウェアの場の理論（SFT）](../sft/software_field_theory.md)・[AAT / SFT Interface](../sft/aat_interface.md)
- [AAT / Lean 編集ガイドライン](../aat/guideline.md)・[Tooling 編集ガイドライン](../tool/guideline.md)・[論文作成ガイドライン](../paper/guideline.md)・[語彙ルール](../workflow/vocabulary.md)
- [ArchSig v0.6.0 製品コンセプト](../tool/archsig_v0_6_0_concept.md)・[ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md)・[ArchSig 公開用語集](../tool/archsig_terminology.md)
- [n1008: 冪等交換構造プログラム](n1008_aat_idempotent_exchange_structure_program.md)
- [n1015: 再構成と理論計算機科学の対応設計](n1015_aat_reconstruction_cs_correspondence_design.md)
- [n1018: ArchSig 実践検証の振り返りと共通構造の強み](n1018_archsig_practical_validation_retrospective.md)
- [n1019: SHIGURE — AAT の意味・量・変更から生成する代数幾何](n1019_shigure_representability_design.md)
- [n1020: SHIGURE の多項式特殊化 — 有限局所自由実現と診断](n1020_shigure_polynomial_specializations.md)
- [n1021: 統合ツールスイート構想 — ソフトウェア工学の Rising Sea](n1021_unified_tool_suite_rising_sea.md)
- [n1022: ArchSig v0.6.0 の強みと論文に向けた研究課題の棚卸し](n1022_archsig_v0_6_0_research_inventory.md)
- [G-137: 安全粗視化の順序と自然選択の存在判定](../../research/goals/G-137-aat-safe-coarsening-order.md)・[G-sft-conway-01: 二位相の不整合としての Conway 障害の幾何化](../../research/goals/G-sft-conway-01.md)
- [Rising Sea 基礎論文](../../outreach/paper/rising-sea/README.md)（[関連研究](../../outreach/paper/rising-sea/ja/12-related-work.md)・[文献一覧](../../outreach/paper/rising-sea/ja/14-references.md)）・[SHIGURE 論文企画](../../outreach/paper/shigure/README.md)
