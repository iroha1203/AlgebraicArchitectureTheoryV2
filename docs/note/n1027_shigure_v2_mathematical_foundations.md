# n1027: SHIGURE v2 の純粋数学基礎 — 高次トポスと算術導来代数幾何による修復・進化・開閉双対

> **古典的な高次トポス理論（HTT）と導来代数幾何（DAG）は、「変更範囲の凍結がない無制限の局所可縮性」「標数 $`0`$ または代数閉体」「すべての射が可逆な groupoid ファイバーと双有理不変量のみへの着目」「全射・閉世界の比較写像」という 4 つの理想化前提の上に築かれている。**
> **本ノートは、変更許可範囲の制限 $`S \subseteq \mathsf{E}`$（$`\mathsf{E}`$ は変更候補集合）・整数環 $`\mathbb{Z}`$ と標数 $`2`$・離散的な非可逆遷移・開世界の部分観測という条件の下で、これら 4 前提が有限反例によって破れる地点を特定する。その破綻点から立ち上がる SHIGURE v2 の純粋数学体系（Ariadne-$`\infty`$・Daedalus・Janus および計算可能なドメイン特殊化）を、設定・定義・不可能性命題・主定理・完全証明・手計算可能な有限具体例として自己完結的にまとめた純粋数学設計ノートである。**

本ノートは、全体構想ノート [n1023（SHIGURE v2 と ArchSig v0.7.0 構想ノート）](n1023_shigure_v2_and_archsig_v0_7_0_design.md) の第I部・第III部で提示した数学構想を、現行の [AAT / SHIGURE 数学本文（第I〜VII部：第1〜24章・付録A–E）](../aat/algebraic_geometric_theory/README.md) と完全に互換な記号体系の上で厳密に定式化・証明したものである（SHIGURE v1 における [n1019](n1019_shigure_representability_design.md)・[n1020](n1020_shigure_polynomial_specializations.md) に相当する SHIGURE v2 の純粋数学設計ノートにあたる）。

数学としての自立性を保つため、直後の**第0節で本理論によって何が言えるようになったのかを直観的に要約**したのち、**第1節〜第5節の本編はツール名・コマンド・LLM などの工学語彙を含まない標準的な純粋数学用語のみで記述**し、すべての主定理に自己完結的な紙上証明と手計算で検算できる最小の有限反例・具体例を与える。なお第2節〜第5節の新規定理群は現時点では紙上証明（Lean 未形式化）であり、既存の `Formal/SHIGURE/`（`Part1`〜`Part6`）に追加公理ゼロで接続する形式化設計を第6節で与える。現行数学本文の未解決問題（問題6.11・11.19・12.12・20.12・21.10・24.8）との対応・解決範囲の台帳および実証ノート（[n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)・[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)・[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md)）との対応辞書は第7節にまとめる。

---

## 0. はじめに —— 簡単に言うと、何が言えるようになったのか

一言で言うと、SHIGURE v1 から SHIGURE v2 への飛躍は次の通りである。

- **これまでの SHIGURE v1** は、**「固定された 1 つの仕様に対して、変更禁止箇所を守ったままどこを直せば整合するか（1 時点の修復）」** を計算できる理論であった。
- **本ノートが構築する SHIGURE v2** は、それを **「仕様が時間とともに変化し、複数人や多数の AI が並列に変更し、しかも全体の一部しか観測できていない現実の開発環境」** へと引き上げ、これまで経験則や比喩でしか扱えなかった現象を**方程式から学習パラメータ 0 個で演繹計算できる**ようにした理論である。

本ノートによって、大きく **5 つのこと** が数学の定理として言えるようになる。

1. **「順序に依存する処理」や「3 者以上の並列変更の衝突」を一括で解ける（Ariadne-$`\infty`$：第2節）**
   - **1 回の局所計算で全通りの凍結パターンに対応**：「ここは変更してはいけない」という凍結条件を課すと、既存の高次トポス理論の貼り合わせは「実際には修復できないのに修復できるように見える余剰な解」を生んで破綻する（命題2.2）。変更候補とその付着先からなる最小閉包（候補閉包）の上で貼り合わせる新定理（定理2.3）により、**局所構造を一度計算しておくだけで、変更候補集合 $`\mathsf{E}`$ の全 $`2^{\lvert\mathsf{E}\rvert}`$ 通りの変更許可範囲に対する修復空間（非可換な順序のずれを含む、定理2.4）を一括で復元**できる。
   - **3 者以上の高次マージ衝突と整数上の最小問い合わせ数**：「A と B は整合、B と C も整合、A と C も整合なのに、3 つ以上を同時にマージした瞬間だけ壊れる高次の干渉」を除算なしで検出できる（定理2.8）。さらに**整数の端数や偶奇のねじれ（非自明な単因子 $`r_{\mathrm{tor}}`$ 個）によって、変更許可範囲内で整数修復が可能かどうかを判定するのに必要な最小問い合わせ回数が、有理数緩和での最小回数 $`m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}}`$ からちょうど $`+r_{\mathrm{tor}}`$ 回増えること**（定理2.7：$`m_{\mathrm{dec},\mathbb{Z}}^{\mathrm{der}} = m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}`$）まで厳密に決まる。
2. **「技術的負債による追加コスト」と「リファクタリングが何回で元を取れるか」を事前計算できる（Daedalus：第3節）**
   - **仕様変更の順序による手戻り＝空間の曲率**：「機能 A→B の順ならすんなり進むのに、B→A の順だと手戻りが起きる」「一時施策を完全に撤去したのに元の設計に戻らず変更に脆くなる（ヒステリシス）」という現象を、離散的な進化空間の**曲率**として厳密な有理数式で計算できる（定理3.2・定理3.3）。
   - **「複雑なコード＝すぐ直すべき負債」ではないことの証明**：外部との接点（セパレータ）で整数の端数や余りの制約が外に漏れない葉モジュールは、内部がどれだけ複雑でも**外部変更に対する追加修復コストが厳密にゼロ（改修する方が純損失）** になり、逆に小規模でも下流で個別補正を重ねた箇所は移行コストが増大する（定理3.7）。
   - **抽象層を導入する損益分岐と「過剰なラッパー」の判定**：密結合な箇所に共通インターフェースを導入すべきかについて、**「あと何回（$`K^*`$ 回）変更が来たら初期コストを回収できるか」**（定理3.6）と、**「追加した自由度 $`k`$ が新しく対応できる要求方向の増分 $`\Delta E`$ と内部の余分な不定性の増分 $`\Delta G`$ の和の上界になる（定理3.8：$`\Delta E + \Delta G \le k`$）ことから、本当に表現力を広げる分割か過剰なラッパーか」** を判定できる。
3. **「一部しか読んでいない段階での安全な三値判定」と「人間・AI への最適な要約」が決まる（Janus 前半：4.1〜4.3節）**
   - **一部しか読んでいない開世界での安全な三値判定**：システム全体のごく一部しか観測できていない段階でも、**一度見つかった具体的な違反や修復不能の根拠は後から観測範囲が広がっても覆らず**、逆に「すべて満たしている」という全称判定だけは未観測要素がない（網羅確認済み）ときに限って昇格させ、未網羅なら安全に「未決」にとどめることができる（定理4.1）。
   - **万能な単一俯瞰図は存在しないが、人間向けと AI 向けの双対が作れる**：「どのような注目点に対しても情報を落とさない単一の要約図は、わずか 3 頂点の三角形ですら存在しない」（命題4.2b）ことを示した上で、**人間には「いま注目している焦点の周囲だけを無損失で縮約した図」** を、**並列 AI には「担当領域の接点に現れる整数偶奇・剰余条件だけを抽出した最小文脈」** を表と裏の双対として導出できる（定理4.2）。
   - **集約による情報漏洩の検出と、同系 AI の共通誤読の解消**：単体の API やログではマスクされていて安全なのに**複数の出力を突き合わせると秘密が推論される「集約漏洩」** を必要十分に捕捉でき、また同系 AI が何台集まって同じ誤読に賛成しても、**独立な決定論的検証器が 1 つ加わるだけで同点を破って原因を特定できる**（しかも非公開パラメータの情報は $`0`$ ビットも漏らさない、定理4.3）。
4. **「健全な多層防御」と「テストだけを通した退化パッチ」を見分けられる（Janus 後半：4.4〜4.5節）**
   - **健全な二重検査と硬直化の分離**：除算を使わない 2 次の検査式（定理4.4）により、**仕様変更には滑らかに追従しつつ不正なデータ破損だけを 2 次障害で阻止する「健全な多層防御」** と、**定数固定式の追加で将来の変更余地を奪ってしまう硬直化**を含む代表的な 4 類型を識別できる。
   - **退化したモック・例外握り潰し・ラッパー隠蔽の検出**：古典的な微分では見逃されていた**ゼロを掛けて式を見かけ上成立させるモックなどの退化**や、**内部の不整合を直さずエラーの握り潰しや外側ラッパーでテストを通しただけのパッチ**を、本来の修復から確実に分離できる（命題4.5・定理4.6）。
5. **目標到達不能（詰み）・資源枯渇を防ぎ、「未変更の外部領域を走査せずに」高速検算できる証明書が作れる（第5節）**
   - **微小な潜在バグを消さない安全証明と一時ブリッジの最小必要数**：実数近似では消えてしまう微小な潜在変位を保持したまま、丸め誤差ゼロの有理数計算で**資源枯渇（サイフォン）や「遷移は続くのに二度と目標へ戻れない到達不能状態」を判定**でき、段階移行で途中停止しないための**一時ブリッジ（一時資源）の最小必要数 $`k^*`$** が求まる（定理5.1b・定理5.1d）。
   - **実行順序の入れ替わりを 1 つの出力整数で見分けるテスト入力**：$`n`$ 種類の非可換な処理の実行順序やリトライ競合を、各段で値を $`n`$ 倍して定数を足す臨界倍率によって、わずか $`1 + \binom{n}{2}`$ の最小入力総和による単一の出力整数だけで一意に復号できる相転移点が決まる（定理5.2c）。
   - **軽量な変更証明書と並列合成**：Law ごとの直積許容残差のもとでこれらの根拠を 5 段の型付き証明書（定義5.3c・定理5.3d）にまとめることで、受け取り側は重い探索ソルバを一切回さず、**未変更の外部領域を走査せずに局所証跡の算術検査だけで全体の安全性を検算**でき、影響範囲が重ならない並列変更どうしを再計算ゼロで合成できる。

純粋数学としての核心は、既存の Lurie（高次トポス）や Toën–Vezzosi / PTVV（導来代数幾何）をそのまま当てはめたのではなく、**「変更範囲の凍結」「整数 $`\mathbb{Z}`$ や標数 $`2`$（ビット演算）」「非可逆な離散遷移」「開世界の部分観測」を導入した瞬間に古典理論が破綻する有限反例をすべて特定し、その破綻点から新しい保存則・曲率・双対定理を構築した**点にある。

---

## 1. 序論：古典理論の 4 前提の破綻と HTT × DAG による $`3 \times 2`$ 骨格

### 1.1 なぜ既存の HTT・DAG の単純適用では破綻するのか

現行の SHIGURE（数学本文 第1〜24章）は、複製余代数・テンソル実現・相対アフィンスキーム・商 1-スタック $`[X/G]`$・2 方向の descent・1-切断アリアドネ（第11章 定理11.5–11.9）と三項保存則（第21章 定理21.17）・有限 Hankel 復元と一様語長（第23–24章）を構成した。その到達点において、数学本文自身が次の 6 つの本質的な未解決問題を明示している：

1. **問題6.11（第6章 6.5節：一般の実現族の表示条件）**：有限フレーム・アトラス、台プロファイル変動族および局所分裂な複製対象の fppf スタック拡張（課題 (2)）、ind-表示、量の生成子・関係表示からなる 4 課題；
2. **問題11.19（第11章 11.9節：射影の核が可換でない修復）**：射影の核が非可換な塔、あるいは非線形な原始操作における範囲相対修復全体の生成と、重なり整合・内部置換・値更新に沿う比較；
3. **問題12.12（第12章 12.6節：一般の非線形・非可換な持ち上げ比較）**：高次整合を保つ修復 groupoid の生成・比較、巡回操作適用族を越える SAGA 完全性、および非可換自己同型を持つ修復の単一可換コホモロジーへの帰着条件；
4. **問題20.12（第20章 20.5節：解の族における選択）および空間粗視化（20.5節 構成20.8–例20.10・20.10節）の拡張**：解の族 $`p: \mathcal{F} \to \mathcal{U}`$ における観測ファイバー共通候補・自己同型固定点／自然切断・指定位相（Zariski / étale）での局所および大域正則切断の存在条件、ならびに多重焦点と整数ねじれを保つ空間縮約双対；
5. **問題21.10（第21章 21.5節：一般の解の族における必要情報）**：非線形・高次・整数解族における判定および解・同型類・groupoid・正則切断出力の十分性と最適問い合わせ数；
6. **問題24.8（第24章 24.6節：一様語長の数量評価と部分操作への拡張）**：一様語長の明示的数量評価（前半）と、有限制御・不等式ガードや資源非負制約を伴う部分操作族の全語判定における決定可能性階層（後半）。

さらに、単一の固定仕様 $`\ell_0`$ 上の修復を越えて「変化する仕様の小圏 $`\mathcal{L}`$ に沿う離散最小費用進化と特異点解消による表示変換」を定式化しようとすると、古典的な高次トポス理論（Joyal–Lurie）および導来代数幾何（Quillen–Illusie, Toën–Vezzosi, PTVV, Khan–Rydh）が暗黙に置いていた **4 つの理想化前提** が具体的な有限反例で破綻する。

```mermaid
flowchart TD
  subgraph Premise["古典 HTT / DAG の 4 つの理想化前提とその有限反例による破綻"]
    B1["前提① 無制限の局所可縮性\n破綻: 範囲凍結 S ⊊ E で通常の引き戻しが\n* ×^h_{B^r Π_r} * ≃ B^{r-1} Π_r ≠ * (命題2.2)"]
    B2["前提② 標数0・代数閉体 (1/r!, 1/2 の存在)\n破綻: Z上の単因子による問い合わせ数増加 (定理2.7)・k≧4非平方零 (定理2.8)\n標数2のPTVV Hessian消滅 (反例4.4c)"]
    B3["前提③ groupoidファイバー接続と双有理不変量のみへの着目\n破綻: 離散Zファイバーでgroupoid曲率が恒等消滅 (命題3.1)\n古典ブローアップの Z→F_2 次元不一致 1 vs 0 (命題3.5)"]
    B4["前提④ 閉世界・全射比較・完全交差\n破綻: 未観測閉因子の偽大域化 (反例4.1c)・Zariski消去の偶奇喪失 (反例4.2c)\n出力核 H^1=0 の盲点 (例4.3c)・余分な退化成分 Tor_1(Ω^1)=0 (命題4.5)"]
  end

  subgraph Core["SHIGURE v2 の 3×2 純粋数学骨格 (本ノート §2–§4)"]
    A["§2 Ariadne-∞ (高次・算術導来アリアドネ)\n[HTT] 候補閉包 Ē 上の印付きKan引き戻し・Peiffer 2-修復・Postnikov (n+2)項保存則\n[DAG] 無限小接Dold-Kan比較・SNF問い合わせ数増加 (+r_tor) とArakelov高さ評価・穿孔k-立方体 o_k とC_2 Tateねじれ"]
    D["§3 Daedalus (印付き二重圏のLax進化と導来ブローアップ)\n[HTT] 印付き二重圏 D(M/L)・3-単体離散Bianchi恒等式・有理曲率閉形式とO'Neill極限・平坦性と単模セパレータ条件\n[DAG] Kempf解消 Tot(S_r^p→Gr) による最小横断数の減少 (K*)・導来ファイバー積の障害次元公式・上界 ΔE+ΔG≦k"]
    J["§4 Janus (開閉Recollement双対とシフト・シンプレクティック構造)\n[HTT] 開世界の三値判定単調性・空間Recollement Q*_F ↔ C*_T (H^2ねじれ=SNF合同)・核群スタック N_l のGiraud-Lurie完全列\n[DAG] PTVV (-1)-シフト臨界軌跡のHasse-Schmidt二次形式 Q_ω (4類型)・退化成分の導来余接ファイバー H^-1(Li*L)"]
  end

  subgraph Dom["計算可能なドメイン特殊化と証明書理論 (§5)"]
    S["§5.1 対数モノイドスキーム Spec Z[N^n] の座標閉部分スキームと最小初期資源数 k*・冪零保持の構文的有理 LDL^T SOS\n§5.2 非可換道代数表現の King θ-安定性・トロピカル残余化Hankel・アフィン変換列の m=n ⇒ 1+C(n,2) 相転移\n§5.3 高次冪等完備化 Idem(W^-1 C)・2プレイヤーゲームのWeil制限不動点 A_min・5段依存GAT G_PCC (検算健全性と ⊞)"]
  end

  B1 --> A
  B2 --> A
  B2 --> J
  B3 --> D
  B4 --> J
  A --> S
  D --> S
  J --> S
```

| 軸 | 古典理論の帰属 | 破綻する有限反例 | 本ノートで確立する SHIGURE v2 の主定理 |
| --- | --- | --- | --- |
| **I-HTT**<br>範囲相対 $`\infty`$-降下 | Joyal–Lurie $`\infty`$-層降下<br>Whitehead 交叉加群 | 命題2.2（$`* \times^h_{B^r\Pi_r} * \simeq B^{r-1}\Pi_r`$）<br>例2.5a（$`\Delta\dim\pi_0 = -1 < 0`$） | **定理2.3**（候補閉包上の印付き Kan 引き戻し）<br>**定理2.4**（非可換 Peiffer 2-アリアドネ）<br>**定理2.5**（Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則） |
| **I-DAG**<br>算術導来修復・干渉 | Quillen–Illusie 余接複体<br>Brantner–Mathew 分割 Lie | 例2.7a（有理可解格子の問い合わせ数増加）<br>定理2.8(1)（$`k \ge 4`$ の非平方零性） | **定理2.6**（無限小接 Dold–Kan 比較と $`+r_S`$ 補償則）<br>**定理2.7**（SNF 単因子による問い合わせ数増加 $`+r_{\mathrm{tor}}`$ と Arakelov 高さ評価）<br>**定理2.8**（穿孔 $`k`$-立方体偏極障害 $`\mathfrak{o}_k`$ と $`C_2`$ Tate ねじれ） |
| **II-HTT**<br>離散仕様進化の幾何 | Lurie 局所共デカルト・ファイブレーション<br>O'Neill リーマン沈め込み | 命題3.1・反例3.1a（離散 $`\mathbb{Z}`$-ファイバーでの groupoid 曲率の恒等消滅） | **定理3.2**（印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$・離散 Bianchi 恒等式・$`W_{\ell_0}^{\mathrm{obs}}`$ と $`B_{\min}`$）<br>**定理3.3**（双線形有理曲率閉形式・Fitting 退化・O'Neill 極限一致）<br>**定理3.4**（計量普遍平坦性と有効セパレータ一意確定・単模 SNF の同値） |
| **II-DAG**<br>導来双有理表示変換 | Khan–Rydh 導来ブローアップ<br>Kempf 行列式解消 | 命題3.5（$`\mathbb{Z}[x,y]/(2x-y^2)`$ の $`\mathbb{Z}\to\mathbb{F}_2`$ ファイバー次元不一致） | **定理3.6**（Kempf 解消 $`\mathrm{Tot}(\mathcal{S}_r^{\oplus p})`$ による最小横断数の減少 $`p\to 1`$ と最小回数 $`K^*`$）<br>**定理3.7**（単模分離部分の外部費用不変性・下流個別補正の費用増大・導来ファイバー積の障害次元公式）<br>**定理3.8**（余接推移完全三角と上界不等式 $`\Delta E + \Delta G \le k`$） |
| **III-HTT**<br>開閉双対・情報流 | Artin–Verdier–Lurie Recollement<br>Giraud 非可換 $`H^1`$ 完全列 | 反例4.1c（非可縮閉因子）<br>反例4.2c（Zariski 偶奇消失）<br>例4.3c（$`\check{H}^1(\mathscr{K}_\ell)=0`$ の盲点） | **定理4.1**（観測・未観測の開閉 Recollement と三値判定の単調性）<br>**定理4.2**（$`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対と $`H^2(W, \Sigma_\partial)_{\mathrm{tors}} =`$ SNF 合同）<br>**定理4.3**（出力・変位保存核 $`\mathscr{N}_\ell`$ の完全列・有限エタール分散・統計的独立な原因特定） |
| **III-DAG**<br>シフト臨界・退化成分 | PTVV シフト・シンプレクティック<br>Connelly プレストレス安定性 | 反例4.4c（標数 $`2`$ の Hessian 消滅）<br>命題4.5（余分な退化成分での $`\mathrm{Tor}_1(\Omega^1)=0`$） | **定理4.4**（除算を含まない Hasse–Schmidt 二次形式 $`Q_\omega`$ と冗長系の代表的な 4 類型の特徴づけ）<br>**定理4.6**（導来余接ファイバー $`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$ と非全射層射の 2 段短完全列による 3 分類） |

### 1.2 現行数学本文（第1〜24章）からの共通記号規約

本ノートを通じて、現行数学本文の記号を一切変更せずに継承する。
- **セル表示と経路合成（第11章 設定11.1）**：有限型付きセル表示を $`K`$、固定された閉部分表示を $`P = K_{\mathrm{fix}}`$、常時許容セルを $`E_0`$、候補セルを $`\mathsf{E}`$、変更許可範囲を $`S \subseteq \mathsf{E}`$ と書く。経路の連接 $`vw`$ は先に経路 $`v`$ を通り次に経路 $`w`$ を通るものとし、対応する操作射の合成は $`L_{vw} = L_w \circ L_v`$ と書く。基準辺を $`\widetilde{L}_e`$、面 $`f`$ の指定比較射を $`u_f`$、核輸送を $`\rho_e`$、経路補正を $`T_w(h)`$、面の欠陥を $`\delta_f`$ と記す。
- **線形補正系と問い合わせ（第21章 構成21.1・定理21.3・定理21.6・定理21.15・定理21.17）**：範囲付き補正空間と障害空間を $`D_S: P_S \to Y`$、余核商写像を $`\pi_S: Y \to Y / \mathrm{im}\,D_S`$、判定の最適な最悪時問い合わせ数を $`m_{\mathrm{dec}}(S)`$ と記す。
- **ホモトピー・導来圏の規約**：すべての射が可逆な圏を数学本文の記法に従い **groupoid**（高次の場合は $`n`$-groupoid）と記す。単体的集合の Kan–Quillen モデル構造（または空間の $`\infty`$-圏 $`\mathcal{S}`$）におけるホモトピー引き戻しを $`X \times^h_Z Y`$、ホモトピー極限を $`\varprojlim^h`$、基点付きホモトピーファイバーを $`\mathrm{hofib}`$ と記す。$`\mathbb{Z}`$ 上の単体的可換環の圏を弱同値で局所化した $`\infty`$-圏（animated 可換環の $`\infty`$-圏）を $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$、導来アフィンスキームの双対 $`\infty`$-圏を $`\mathrm{dAff}_{\mathbb{Z}} = \mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})^{\mathrm{op}}`$ と書く。コホモロジー次数規約として、余接複体 $`\mathbb{L}_{X/Y}`$ は連結な場合 $`(-\infty, 0]`$、Artin スタックでは $`(-\infty, 1]`$ に台を持ち、双対である接複体 $`\mathbb{T}_{X/Y} = \mathbb{L}_{X/Y}^\vee`$ は $`[-1, +\infty)`$ に台を持つものとする。

---

## 2. Ariadne-$`\infty`$（高次・算術導来アリアドネ）

本節では、固定部分 $`P = K_{\mathrm{fix}}`$ と変更許可範囲 $`S \subseteq \mathsf{E}`$ に相対的な修復の理論（第11章および第21章 定理21.17・定理21.25）を、高次 Kan 複体（$`n`$-groupoid）、非可換 Whitehead 交叉加群、および $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の導来 Artin スタックへと拡張する。これにより、問題11.19・問題12.12 の交叉加群および穿孔立方体モデルにおける範囲相対修復・可換帰着と、問題21.10 のうち高次 Postnikov・導来接・$`\mathbb{Z}`$-SNF 族における存在判定の最適な問い合わせ数を与える定理群（**Ariadne-$`\infty`$** と定義する）を証明する。

### 2.1 範囲付き $`n`$-切断修復複体と通常の $`\infty`$-層降下の不成立

**設定2.1（閉部分表示の有限 site・候補セル・$`n`$-切断修復 Kan 複体）.**
整数 $`n \ge 1`$ を固定する。有限の型付きセル表示 $`K`$ は、次元 $`0 \le p \le n+2`$ の有限集合族 $`(K_p)_{0 \le p \le n+2}`$ であって、各セル $`\sigma \in K_p`$（$`p \ge 1`$）が終点 $`t(\sigma) \in K_0`$ と低次付着セル集合 $`\mathrm{supp}(\sigma) \subseteq \bigsqcup_{0 \le q < p} K_q`$（$`p=1`$ では始点 $`s(e)`$ と終点 $`t(e)`$、$`p=2`$ では始点・終点を共有する平行経路対 $`\ell_f, r_f`$ の構成セル、$`p=3`$ では平行な面書換え列対 $`\gamma_g, \gamma'_g`$ の構成セル、$`p \ge 4`$ では高次書換え関係の付着セル）を備えたものとする。

部分族 $`X = (X_p)_{0 \le p \le n+2}`$（$`X_p \subseteq K_p`$）がすべての $`p \ge 1`$ と $`\sigma \in X_p`$ に対して $`\mathrm{supp}(\sigma) \subseteq X`$ を満たすとき、$`X`$ を**閉部分表示**と呼ぶ。$`K`$ の閉部分表示全体が包含関係でなす有限束を $`\mathrm{Cl}(K)`$ と書き、各 $`X \in \mathrm{Cl}(K)`$ に対して $`\bigcup_{i \in I} (U_i)_p = X_p`$（$`0 \le p \le d`$）を満たす有限族 $`\{U_i \hookrightarrow X\}_{i \in I}`$（$`U_i \in \mathrm{Cl}(K)`$）を次元 $`d`$ までの**有限閉被覆**と定めることで、$`\mathrm{Cl}(K)`$ を有限 site とみなす。

固定された閉部分表示 $`P = K_{\mathrm{fix}} \in \mathrm{Cl}(K)`$ を一つ取り、任意の $`X \in \mathrm{Cl}(K)`$ に対して $`P_X := P \cap X \in \mathrm{Cl}(X)`$ と置く。次元 $`1 \le r \le n`$ において固定部分の外にあるセル集合を、**常時許容セル** $`E_{0,r}`$ と名前付きの**候補セル** $`\mathsf{E}_r`$ に直和分割する：

```math
K_r \setminus P_r = E_{0,r} \sqcup \mathsf{E}_r \quad (1 \le r \le n), \qquad E_0 := \bigsqcup_{r=1}^n E_{0,r}, \qquad \mathsf{E} := \bigsqcup_{r=1}^n \mathsf{E}_r.
```

任意の部分集合 $`S \subseteq \mathsf{E}`$ を**許可範囲**と呼び、$`S_r := S \cap \mathsf{E}_r`$ と置く（$`n=1`$ のとき $`E_0 = E_{0,1},\ \mathsf{E} = \mathsf{E}_1`$ は第11章 設定11.1の分割に一致する）。

さらに、各頂点 $`v \in K_0`$ に内部次数 $`[-(n-1), 0]`$ に台を持つアーベル群（または体 $`k`$ 上の有限次元ベクトル空間）のコチェイン複体

```math
\mathcal{A}_v^\bullet = \Bigl[\mathcal{A}_v^{-(n-1)} \xrightarrow{\;\partial_v^{-(n-1)}\;} \mathcal{A}_v^{-(n-2)} \xrightarrow{\;\partial_v^{-(n-2)}\;} \cdots \xrightarrow{\;\partial_v^{-1}\;} \mathcal{A}_v^0\Bigr]
```

を割り当て、各辺 $`e \in K_1`$（始点 $`s(e)`$、終点 $`t(e)`$）に沿う複体の同型 $`\rho_e: \mathcal{A}_{s(e)}^\bullet \xrightarrow{\sim} \mathcal{A}_{t(e)}^\bullet`$ が各 2-セル $`f \in K_2`$ 上で $`\rho_{\ell_f} = \rho_{r_f}`$ を満たすとする。さらに各内部次数 $`-(n-1) \le s \le 0`$ に対し、セル複体の水平微分 $`d_X^p: C^p(X, P_X; \mathcal{A}^s) \to C^{p+1}(X, P_X; \mathcal{A}^s)`$（ただし $`C^p(X, P_X; \mathcal{A}^s) := \prod_{\sigma \in X_p \setminus P_p} \mathcal{A}_{t(\sigma)}^s`$）が $`d_X^{p+1} \circ d_X^p = 0`$ および $`\partial^s \circ d_X^p = d_X^p \circ \partial^s`$ を満たすとする（非可換な $`n=2`$ の一般設定は §2.3 で定式化する）。このとき $`X \in \mathrm{Cl}(K)`$ 上の無制限全複体 $`\mathcal{T}_{\mathsf{E}}^\bullet(X, P_X)`$ を、次数 $`-(n-1) \le q \le 3`$ において

```math
\mathcal{T}_{\mathsf{E}}^q(X, P_X) := \bigoplus_{\substack{p+s=q \\ p \ge 0,\ -(n-1) \le s \le 0}} C^p(X, P_X; \mathcal{A}^s) \;\; (-(n-1) \le q \le 1), \qquad \mathcal{T}_{\mathsf{E}}^{1+m}(X, P_X) := \bigoplus_{r=1}^n C^{r+m}(X, P_X; \mathcal{A}^{1-r}) \;\; (m \in \{1, 2\})
```

と定め、全微分 $`D_X^q: \mathcal{T}_{\mathsf{E}}^q(X, P_X) \to \mathcal{T}_{\mathsf{E}}^{q+1}(X, P_X)`$ を $`c_{p,s} \in C^p(X, P_X; \mathcal{A}^s)`$ 上で $`D_X^q(c_{p,s}) := d_X^p(c_{p,s}) + (-1)^p \partial^s(c_{p,s})`$（$`q=2`$ では $`\mathcal{T}_{\mathsf{E}}^3`$ への誘導成分）と定める（$`q < -(n-1)`$ または $`q > 3`$ では $`\mathcal{T}_{\mathsf{E}}^q := 0`$ とする）。固定部分 $`P`$ 上で消える大域欠陥コサイクル $`\delta \in \mathcal{T}_{\mathsf{E}}^2(K, P)`$（$`D_K^2 \delta = 0`$）を固定し、$`\delta_X := \delta|_X`$ と書く。

許可範囲 $`S \subseteq \mathsf{E}`$ に対し、禁止候補セル $`\sigma \in \mathsf{E}_p \setminus S_p`$ 上の成分を零に凍結した部分空間を

```math
\widetilde{\mathcal{T}}_S^q(X, P_X) := \Bigl\{ c = (c_{p,s})_{p+s=q} \in \mathcal{T}_{\mathsf{E}}^q(X, P_X) \;\Big|\; \forall p \in \{1,\dots,n\},\ \forall \sigma \in (\mathsf{E}_p \setminus S_p) \cap X_p,\ (c_{p, q-p})_\sigma = 0 \Bigr\} \quad (-(n-1) \le q \le 1)
```

と置き、次数 $`q = 2, 1, 0, \dots, -(n-1)`$ の降下帰納法によって**範囲付き $`n`$-切断 Dold–Kan 修復複体** $`\mathcal{T}_S^\bullet(X, P_X) \subseteq \mathcal{T}_{\mathsf{E}}^\bullet(X, P_X)`$ を

```math
\mathcal{T}_S^2(X, P_X) := \mathcal{T}_{\mathsf{E}}^2(X, P_X), \qquad \mathcal{T}_S^1(X, P_X) := \widetilde{\mathcal{T}}_S^1(X, P_X), \qquad \mathcal{T}_S^q(X, P_X) := \widetilde{\mathcal{T}}_S^q(X, P_X) \cap (D_X^q)^{-1}\bigl(\mathcal{T}_S^{q+1}(X, P_X)\bigr) \quad (-(n-1) \le q \le 0)
```

と定義する。これに対応する **$`n`$-切断修復 Kan 複体（修復 $`n`$-groupoid）** $`\mathscr{R}_S^{(n)}(X, P_X) := \mathrm{MC}_\bullet\bigl(\mathcal{T}_S^\bullet(X, P_X), -\delta_X\bigr)`$ を、次のアフィン Maurer–Cartan / Dold–Kan 単体的集合として定める。各単体次数 $`m \ge 0`$ に対し、$`m`$-単体 $`\omega \in \mathscr{R}_S^{(n)}(X, P_X)_m`$ は $`[m] = \{0, 1, \dots, m\}`$ の非空部分集合で添字付けられたコチェイン族 $`\omega = (\omega_\tau)_{\varnothing \neq \tau \subseteq [m]}`$（$`\omega_\tau \in \mathcal{T}_S^{2 - \lvert\tau\rvert}(X, P_X)`$）であって

```math
D_X^1(\omega_{\{i\}}) = -\delta_X \quad (0 \le i \le m), \qquad D_X^{1-p}(\omega_\tau) = \sum_{j=0}^p (-1)^j \omega_{\tau \setminus \{i_j\}} \quad (\tau = \{i_0 < \cdots < i_p\},\ p \ge 1)
```

を満たすものとし、順序保存写像 $`\phi: [\ell] \to [m]`$ に沿う単体的構造射を、$`\phi|_\sigma`$ が単射のとき $`(\phi^*\omega)_\sigma := \omega_{\phi(\sigma)}`$, 単射でないとき $`(\phi^*\omega)_\sigma := 0`$ で定める。

アフィン Dold–Kan 対応により $`\mathscr{R}_S^{(n)}(X, P_X)`$ は $`(n+1)`$-余骨格的な $`n`$-切断 Kan 複体であり、$`\mathscr{R}_S^{(n)}(X, P_X) \neq \varnothing \iff [\delta_X] = 0 \in H^2(\mathcal{T}_S^\bullet(X, P_X))`$、かつ任意の基点 $`x_0 \in \mathscr{R}_S^{(n)}(X, P_X)_0`$ において

```math
\pi_0\bigl(\mathscr{R}_S^{(n)}(X, P_X)\bigr) \cong H^1\bigl(\mathcal{T}_S^\bullet(X, P_X)\bigr)\ \text{（torsor）}, \qquad \pi_k\bigl(\mathscr{R}_S^{(n)}(X, P_X), x_0\bigr) \cong H^{1-k}\bigl(\mathcal{T}_S^\bullet(X, P_X)\bigr) \quad (1 \le k \le n)
```

（$`k > n`$ では $`\pi_k = 0`$）が成り立つ。$`n = 1`$ のとき $`\mathscr{R}_S^{(1)}(K, P)`$ は第11章 定義11.4の修復 groupoid $`\mathscr{R}_S(K)`$ の神経 $`N\mathscr{R}_S(K)`$ に一致する。

**命題2.2（範囲制限下での通常の $`\infty`$-層降下の不成立と次数シフトした余剰類の発生）.**
任意の整数 $`n \ge 1`$、任意の次数 $`1 \le r \le n`$、および任意の非自明なアーベル群 $`\Pi_r \neq 0`$ を取る。このとき、2 本の辺からなる有限セル表示 $`K`$、固定閉部分表示 $`P`$、次元 $`n+2`$ までの有限閉被覆 $`K = U_1 \cup U_2`$（重なり $`W := U_1 \cap U_2`$）、候補集合 $`\mathsf{E}`$、および許可範囲 $`S = \varnothing \subsetneq \mathsf{E}`$ が存在して、大域および各被覆片上の修復 Kan 複体がすべて可縮

```math
\mathscr{R}_S^{(n)}(K, P) \simeq *, \qquad \mathscr{R}_{S \cap U_1}^{(n)}(U_1, P_{U_1}) \simeq *, \qquad \mathscr{R}_{S \cap U_2}^{(n)}(U_2, P_{U_2}) \simeq *
```

であるにもかかわらず、重なり上の通常のホモトピー引き戻しが

```math
\mathscr{R}_{S \cap U_1}^{(n)}(U_1, P_{U_1}) \;\times^h_{\;\mathscr{R}_{S \cap W}^{(n)}(W, P_W)}\; \mathscr{R}_{S \cap U_2}^{(n)}(U_2, P_{U_2}) \;\simeq\; * \times^h_{B^r \Pi_r} * \;\simeq\; \Omega(B^r \Pi_r) \;\simeq\; B^{r-1}\Pi_r \;\not\simeq\; *
```

となる。特に、通常のホモトピー引き戻しは $`r = 1`$ において実在しない見かけ上の大域修復同型類 $`\pi_0 \cong \Pi_1 \neq 0`$ を、また $`r \ge 2`$ において次数が 1 段下がった見かけ上の高次自己同型群 $`\pi_{r-1} \cong \Pi_r \neq 0`$ を生じさせ、比較射 $`\mathscr{R}_S^{(n)}(K, P) \to \mathscr{R}_{S \cap U_1}^{(n)}(U_1, P_{U_1}) \times^h_{\mathscr{R}_{S \cap W}^{(n)}(W, P_W)} \mathscr{R}_{S \cap U_2}^{(n)}(U_2, P_{U_2})`$ は弱ホモトピー同値にならない。

**証明.**
3 頂点 $`K_0 = \{p, w, q\}`$ と 2 本の有向辺 $`K_1 = \{e_1: p \to w,\; e_2: w \to q\}`$ のみからなり、2 次以上のセルを持たない（$`K_m = \varnothing,\ m \ge 2`$）1 次元セル表示 $`K`$ を取る（第11章 例11.15 の高次化）。固定閉部分表示を $`P := (\{p, q\}, \varnothing)`$、候補セル集合を $`\mathsf{E}_1 := \{e_1, e_2\}`$（$`\mathsf{E}_{\ge 2} = \varnothing,\ E_0 = \varnothing`$）、許可範囲を $`S := \varnothing`$、大域欠陥を $`\delta := 0`$ と定める。閉部分表示 $`U_1 := (\{p, w\}, \{e_1\})`$ と $`U_2 := (\{w, q\}, \{e_2\})`$ は $`K`$ の全セルを覆う有限閉被覆をなし、その共通部分は辺を 1 本も含まない離散頂点 $`W = U_1 \cap U_2 = (\{w\}, \varnothing)`$（$`P_W = \varnothing`$）となる。頂点 $`w`$ の $`K`$ 内における開星近傍 $`\mathrm{st}_K(W) = \{w, e_1, e_2\}`$ は禁止辺 $`e_1, e_2`$ を含むが、閉部分表示 $`W`$ 自体はそれらを含まない。

各頂点 $`v \in K_0`$ 上の内部複体 $`\mathcal{A}_v^\bullet`$ を単一内部次数 $`s = 1 - r`$ にのみ $`\Pi_r`$ を持つ複体（$`\mathcal{A}_v^{1-r} := \Pi_r`$, 他次数は $`0`$）とし、$`\rho_{e_1} = \rho_{e_2} = \mathrm{id}_{\Pi_r}`$ とする。任意の $`X \in \mathrm{Cl}(K)`$ 上で非自明となり得る全次数は $`q = 2 - r`$（辺成分 $`C^1(X, P_X; \Pi_r)`$）と $`q = 1 - r`$（頂点成分 $`C^0(X, P_X; \Pi_r)`$）のみであり、その間の微分は水平微分 $`d_X^0`$ に一致する。

1. $`X = K`$ のとき：$`K_1 \setminus P_1 = \{e_1, e_2\} = \mathsf{E}_1 \setminus S_1`$ より $`\mathcal{T}_\varnothing^{2-r}(K, P) = 0`$ である。頂点成分は $`C^0(K, P; \Pi_r) = \Pi_r`$（座標 $`b_w`$）かつ $`d_K^0(b_w) = (b_w, -b_w)`$ であるから、$`\mathcal{T}_\varnothing^{1-r}(K, P) = (d_K^0)^{-1}(0) = 0`$ となり、$`\mathscr{R}_\varnothing^{(n)}(K, P) = *`$ である。
2. $`X = U_1, U_2`$ のとき：$`U_1`$ は禁止辺 $`e_1`$ を含み $`d_{U_1}^0(b_w) = b_w`$ が単射ゆえ $`\mathcal{T}_\varnothing^\bullet(U_1, P_{U_1}) = 0`$、同様に $`U_2`$ も禁止辺 $`e_2`$ を含み $`d_{U_2}^0(b_w) = -b_w`$ が単射ゆえ $`\mathcal{T}_\varnothing^\bullet(U_2, P_{U_2}) = 0`$ となる。したがって $`\mathscr{R}_\varnothing^{(n)}(U_1, P_{U_1}) = * = \mathscr{R}_\varnothing^{(n)}(U_2, P_{U_2})`$ である。
3. $`X = W`$ のとき：$`W_1 = \varnothing`$ より $`C^1(W, P_W; \Pi_r) = 0`$ であり、$`d_W^0: \Pi_r \to 0`$ は零写像に退化する。0-セルは $`\mathsf{E}`$ に属さないため $`\mathcal{T}_\varnothing^{1-r}(W, P_W) = (d_W^0)^{-1}(0) = \Pi_r`$ が残り、$`\mathcal{T}_\varnothing^\bullet(W, P_W) = \Pi_r[r-1]`$、すなわち $`\mathscr{R}_\varnothing^{(n)}(W, P_W) = \mathrm{MC}_\bullet(\Pi_r[r-1], 0) \simeq K(\Pi_r, r) = B^r\Pi_r`$ となる。

基点付き連結空間 $`B^r\Pi_r`$（$`r \ge 1`$）上の標準経路ファイブレーション $`P(B^r\Pi_r) \twoheadrightarrow B^r\Pi_r`$ に沿う引き戻しにより $`* \times^h_{B^r\Pi_r} * \simeq \Omega(B^r\Pi_r) \simeq B^{r-1}\Pi_r`$ が成り立つ。$`\Pi_r \neq 0`$ より $`r = 1`$ で $`\pi_0 \cong \Pi_1 \neq 0`$、$`r \ge 2`$ で $`\pi_{r-1} \cong \Pi_r \neq 0`$ となり、可縮な大域修復複体 $`*`$ と決して弱ホモトピー同値にならない。□

---

### 2.2 候補閉包上の印付き Kan 引き戻しによる $`\infty`$-降下と全 $`2^{\lvert\mathsf{E}\rvert}`$ 範囲の一括局所復元

**定義2.2a（候補閉包と局所印付きフレーム）.**
設定2.1の下で、すべての候補セル $`\bigcup_{r=1}^n \mathsf{E}_r`$ を含む $`K`$ の最小の閉部分表示を**候補閉包**と呼び、

```math
\overline{\mathsf{E}} := \mathrm{cl}\Bigl(\bigcup_{r=1}^n \mathsf{E}_r\Bigr) = \bigcap\Bigl\{ Y \in \mathrm{Cl}(K) \;\Big|\; \bigcup_{r=1}^n \mathsf{E}_r \subseteq Y \Bigr\} \in \mathrm{Cl}(K)
```

と定める（$`\overline{\mathsf{E}}`$ は次元 $`n`$ 以下のセルのみからなる閉部分表示である）。また有限族 $`\mathcal{U} = \{U_i\}_{i \in I}`$（$`U_i \in \mathrm{Cl}(K)`$）に対し、各 $`i \in I`$ における他被覆片との重なり閉部分表示を $`W_i := \bigcup_{j \in I \setminus \{i\}} (U_i \cap U_j)`$、**局所印付きフレーム**を $`M_i := W_i \cup (\overline{\mathsf{E}} \cap U_i) \in \mathrm{Cl}(U_i)`$ と定める。被覆神経 $`N(\mathcal{U})`$ を $`U_\alpha := \bigcap_{i \in \alpha} U_i \neq \varnothing`$ なる非空有限部分集合 $`\alpha \subseteq I`$ が包含関係でなす単体半順序集合とし、$`P_\alpha := P \cap U_\alpha`$ と書く。

**定理2.3（印付き Kan 引き戻しによる $`\infty`$-降下と局所強変形レトラクトからの全 $`2^{\lvert\mathsf{E}\rvert}`$ 範囲一括復元）.**
設定2.1の下で $`P_{\overline{\mathsf{E}}} := P \cap \overline{\mathsf{E}}`$ と置く。このとき次の三主張が成り立つ。

1. **（候補閉包への制限の Kan ファイブレーション性）** 候補閉包 $`\overline{\mathsf{E}}`$ が 2 次以上のセルを含むか否かにかかわらず、無制限修復 Kan 複体の制限射
   ```math
   \mathrm{res}_{\overline{\mathsf{E}}}: \; \mathscr{R}_{\mathsf{E}}^{(n)}(K, P) \;\twoheadrightarrow\; \mathscr{R}_{\mathsf{E}}^{(n)}\bigl(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}\bigr)
   ```
   は単体的集合の **Kan ファイブレーション**である。
2. **（全範囲に対する厳密・ホモトピー引き戻し正方形）** 任意の許可範囲 $`S \subseteq \mathsf{E}`$ に対して、単体的集合の可換正方形
   ```math
   \begin{array}{ccc}
   \mathscr{R}_S^{(n)}(K, P) & \xrightarrow{\;\mathrm{res}_{\overline{\mathsf{E}}, S}\;} & \mathscr{R}_S^{(n)}\bigl(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}\bigr) \\[4pt]
   \downarrow & & \downarrow \\[4pt]
   \mathscr{R}_{\mathsf{E}}^{(n)}(K, P) & \xrightarrow[\;\mathrm{res}_{\overline{\mathsf{E}}}\;]{} & \mathscr{R}_{\mathsf{E}}^{(n)}\bigl(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}\bigr)
   \end{array}
   ```
   は厳密な引き戻し（strict pullback）であり、かつ $`\mathrm{res}_{\overline{\mathsf{E}}}`$ が Kan 複体間の Kan ファイブレーションであることからそのまま**ホモトピー引き戻し正方形**でもある。
3. **（範囲に依存しない単一の局所強変形レトラクト表現からの一括復元）** $`\mathcal{U} = \{U_i\}_{i \in I}`$ を $`K`$ の次元 $`n+1`$ までの全セルを覆う任意の有限閉被覆とし、各被覆片 $`U_i`$ 上の純内部部分複体
   ```math
   \mathcal{K}_i^\bullet := \ker\Bigl(\mathcal{T}_{\mathsf{E}}^\bullet(U_i, P_i) \longrightarrow \mathcal{T}_{\mathsf{E}}^\bullet(M_i, P \cap M_i)\Bigr)
   ```
   が可縮な直和因子と内部コホモロジー複体へ分裂する（特に各 $`\mathcal{A}_v^\bullet`$ が体 $`k`$ 上の有限次元複体であれば常に成立する）とする。このとき、許可範囲 $`S`$ に一切依存せず各 $`U_i`$ ごとに**一度だけ**、$`M_i`$ 外の可縮内部部分複体を強変形レトラクト（SDR）によって消去（内部核ホモトピーファイバー $`N_i^\infty := \mathrm{MC}_\bullet(H^{\le 1}(\mathcal{K}_i^\bullet), 0)`$ を保持）した局所 Kan 複体表現 $`q_{i,*}: \mathscr{R}_{\mathsf{E}}^{(n)}(U_i, P_i) \xrightarrow{\sim} \mathcal{I}_i^\infty`$（$`\lvert\alpha\rvert \ge 2`$ では $`\mathcal{I}_\alpha^\infty := \mathscr{R}_{\mathsf{E}}^{(n)}(U_\alpha, P_\alpha)`$）を構成できる。さらに、この単一の局所表現族から**すべての許可範囲 $`S \subseteq \mathsf{E}`$（全 $`2^{\lvert\mathsf{E}\rvert}`$ 通り）に対して同時に**弱ホモトピー同値
   ```math
   \mathscr{R}_S^{(n)}(K, P) \;\xrightarrow{\;\sim\;}\; \Bigl(\varprojlim_{\alpha \in N(\mathcal{U})}^{\!h} \mathcal{I}_\alpha^\infty\Bigr) \;\times^h_{\;\mathscr{R}_{\mathsf{E}}^{(n)}(\overline{\mathsf{E}},\, P \cap \overline{\mathsf{E}})}\; \mathscr{R}_S^{(n)}\bigl(\overline{\mathsf{E}},\, P \cap \overline{\mathsf{E}}\bigr)
   ```
   が成立する。

**証明.**
**第1段階：ホーン充填による $`\mathrm{res}_{\overline{\mathsf{E}}}`$ の Kan ファイブレーション性（主張 1）.**
$`\overline{\mathsf{E}}, P \in \mathrm{Cl}(K)`$ はともに閉部分表示であるため、コチェイン制限射 $`\mathrm{res}_{\overline{\mathsf{E}}}: \mathcal{T}_{\mathsf{E}}^\bullet(K, P) \to \mathcal{T}_{\mathsf{E}}^\bullet(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}})`$ は全微分と可換な複体射であり、全次数 $`q \le 1`$ において外部セル $`K \setminus (\overline{\mathsf{E}} \cup P)`$ 上の成分を $`0`$ と置く零延長切断 $`\mathrm{ext}_0: \mathcal{T}_{\mathsf{E}}^q(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}) \hookrightarrow \mathcal{T}_{\mathsf{E}}^q(K, P)`$（$`\mathrm{res}_{\overline{\mathsf{E}}} \circ \mathrm{ext}_0 = \mathrm{id}`$）を持つ。

任意の $`m \ge 1`$ と $`0 \le k \le m`$ に対し、ホーン包含 $`\Lambda^m_k \hookrightarrow \Delta^m`$ に沿う持ち上げ問題 $`(\lambda: \Lambda^m_k \to \mathscr{R}_{\mathsf{E}}^{(n)}(K, P),\ \bar{\omega}: \Delta^m \to \mathscr{R}_{\mathsf{E}}^{(n)}(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}))`$ を考える。余次元 1 面を $`F_j := [m] \setminus \{j\}`$ と書く。ホーン $`\lambda`$ は $`\tau \notin \{[m], F_k\}`$ なるすべての非空 $`\tau \subseteq [m]`$ 上の整合的コチェイン $`\omega_\tau \in \mathcal{T}_{\mathsf{E}}^{2-\lvert\tau\rvert}(K, P)`$（$`\mathrm{res}_{\overline{\mathsf{E}}}(\omega_\tau) = \bar{\omega}_\tau`$）を与える。
- $`1 \le m \le n`$ のとき：$`1 - m \le 0`$ ゆえ $`\omega_{[m]} := \mathrm{ext}_0(\bar{\omega}_{[m]}) \in \mathcal{T}_{\mathsf{E}}^{1-m}(K, P)`$ と定め、欠けた第 $`k`$ 面を
  ```math
  \omega_{F_k} := (-1)^k \left( D_K^{1-m}(\omega_{[m]}) - \sum_{\substack{0 \le j \le m \\ j \neq k}} (-1)^j \omega_{F_j} \right)
  ```
  と定義する。複体射性より $`\mathrm{res}_{\overline{\mathsf{E}}}(\omega_{F_k}) = \bar{\omega}_{F_k}`$ である。また $`m = 1`$ では $`D_K^1(\omega_{\{k\}}) = -\delta`$ と $`D_K^1 \circ D_K^0 = 0`$ から $`D_K^1(\omega_{F_k}) = -\delta`$ が従う（$`\overline{\mathsf{E}}`$ が面を含まない場合でも、始点の大域解を外部で共変更新した終点は大域方程式を自動充足する）。$`2 \le m \le n`$ でも $`D_K^{2-m} \circ D_K^{1-m} = 0`$ と既知面 $`\omega_{F_j}`$（$`j \neq k`$）の単体関係式を代入すれば、$`k`$ を含まない余次元 2 部分集合 $`[m] \setminus \{j, \ell\}`$ の寄与が逆符号で対になって相殺し、$`F_k`$ の単体関係式が成立する。
- $`m = n + 1`$ のとき：$`\mathcal{T}_{\mathsf{E}}^{-n} = 0`$ より $`\omega_{[n+1]} := 0`$, $`\omega_{F_k} := -(-1)^k \sum_{j \neq k} (-1)^j \omega_{F_j}`$ と置けば、$`\overline{\mathsf{E}}`$ 上で $`\sum_{j=0}^{n+1}(-1)^j \bar{\omega}_{F_j} = 0`$ が成り立っているため $`\mathrm{res}_{\overline{\mathsf{E}}}(\omega_{F_k}) = \bar{\omega}_{F_k}`$ となり、同じ余次元 2 相殺から単体条件を満たす。$`m \ge n + 2`$ では $`\mathcal{T}_{\mathsf{E}}^{2-m} = \mathcal{T}_{\mathsf{E}}^{1-m} = 0`$ より零元が一意に充填する。

**第2段階：厳密・ホモトピー引き戻し正方形（主張 2）.**
任意の $`S \subseteq \mathsf{E}`$ に対し、降下帰納法で全次数 $`q`$ における等式 $`\mathcal{T}_S^q(K, P) = (\mathrm{res}_{\overline{\mathsf{E}}})^{-1}(\mathcal{T}_S^q(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}}))`$ を確かめる。$`q = 2`$ は自明であり、$`q = 1`$ は禁止セル $`\mathsf{E} \setminus S`$ がすべて $`\overline{\mathsf{E}}`$ に属することから従う。$`q \le 0`$ では $`\mathsf{E} \subseteq \overline{\mathsf{E}}`$ より $`c \in \widetilde{\mathcal{T}}_S^q(K, P) \iff \mathrm{res}_{\overline{\mathsf{E}}}(c) \in \widetilde{\mathcal{T}}_S^q(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}})`$ である。

さらに帰納法の仮定と $`\mathrm{res}_{\overline{\mathsf{E}}} \circ D_K^q = D_{\overline{\mathsf{E}}}^q \circ \mathrm{res}_{\overline{\mathsf{E}}}`$ から $`D_K^q(c) \in \mathcal{T}_S^{q+1}(K, P) \iff D_{\overline{\mathsf{E}}}^q(\mathrm{res}_{\overline{\mathsf{E}}}(c)) \in \mathcal{T}_S^{q+1}(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}})`$ を得る。よって $`\mathrm{MC}_\bullet(-, -\delta)`$ を施した正方形は厳密引き戻しであり、全頂点が Kan 複体かつ下辺 $`\mathrm{res}_{\overline{\mathsf{E}}}`$ が Kan ファイブレーションであるから、Kan–Quillen モデル構造の右固有性によりホモトピー引き戻しを表す。

**第3段階：無制限 Čech 降下と $`M_i`$ 相対強変形レトラクトによる一括復元（主張 3）.**
$`\mathcal{U} = \{U_i\}_{i \in I}`$ は次元 $`n+1`$ までの全セルを覆うため、各セル $`\sigma \in K_p \setminus P_p`$（$`p \le n+1`$）を含む添字集合 $`I_\sigma = \{i \in I \mid \sigma \in U_i\}`$ は非空有限集合であり、その添加単体複体は縮約鎖ホモトピーを持つ完全列となる。よって各次数 $`q \in [-(n-1), 2]`$ で無制限複体 $`\mathcal{T}_{\mathsf{E}}^q`$ の Čech 複体は完全であり、Bousfield–Kan 降下同値 $`\mathscr{R}_{\mathsf{E}}^{(n)}(K, P) \xrightarrow{\sim} \varprojlim_{\alpha \in N(\mathcal{U})}^h \mathscr{R}_{\mathsf{E}}^{(n)}(U_\alpha, P_\alpha)`$ が $`\mathscr{R}_{\mathsf{E}}^{(n)}(\overline{\mathsf{E}}, P_{\overline{\mathsf{E}}})`$ 上で成り立つ。

次に各 $`U_i`$ において、仮定より純内部部分複体 $`\mathcal{K}_i^\bullet = \mathcal{T}_{\mathsf{E}}^\bullet(U_i, P_i \cup M_i)`$ を $`\mathcal{H}_i^\bullet \oplus \mathcal{C}_i^{\bullet, \mathrm{acyc}}`$（$`\mathcal{H}_i^\bullet \cong (H^\bullet(\mathcal{K}_i^\bullet), 0)`$、$`\mathcal{C}_i^{\bullet, \mathrm{acyc}}`$ は可縮部分複体）へ分解する。

商複体 $`\mathcal{T}_i^{\mathrm{red}, \bullet} := \mathcal{T}_{\mathsf{E}}^\bullet(U_i, P_i) / \mathcal{C}_i^{\bullet, \mathrm{acyc}}`$ によって $`\mathcal{I}_i^\infty := \mathrm{MC}_\bullet(\mathcal{T}_i^{\mathrm{red}, \bullet}, -q_i(\delta_{U_i}))`$ と置けば、$`\mathcal{C}_i^{\bullet, \mathrm{acyc}} \subseteq \ker(\mathrm{res}_{M_i})`$ ゆえ $`W_i`$ および $`\overline{\mathsf{E}} \cap U_i`$ への制限を一切変えない自明 Kan ファイブレーション $`\mathscr{R}_{\mathsf{E}}^{(n)}(U_i, P_i) \xrightarrow{\sim} \mathcal{I}_i^\infty`$ が得られる。ホモトピー極限とホモトピー引き戻しのホモトピー不変性から、第2段階の正方形へ代入して全 $`S \subseteq \mathsf{E}`$ に対する主張 3 の同値を得る。□

---

### 2.3 非可換 Peiffer 2-アリアドネと中心拡大における可換コホモロジー帰着（問題11.19・問題12.12）

**設定2.3a（Whitehead 交叉加群束と強い opcartesian 基準操作）.**
3 次元までの有限型付きセル表示 $`K = (K_0, K_1, K_2, K_3)`$、固定閉部分表示 $`P = K_{\mathrm{fix}}`$、候補分割 $`K_1 \setminus P_1 = E_{0,1} \sqcup \mathsf{E}_1`$, $`K_2 \setminus P_2 = E_{0,2} \sqcup \mathsf{E}_2`$（$`\mathsf{E} = \mathsf{E}_1 \sqcup \mathsf{E}_2`$）を取る。圏の塔 $`\mathcal{E} \xrightarrow{p} \mathcal{B} \xrightarrow{q} \mathcal{D}`$ 上で第11章 設定11.1 と同様に各頂点の対象 $`X_v \in \mathcal{E}`$、強い opcartesian 基準辺 $`\widetilde{L}_e: X_s \to X_t`$、および各面 $`f \in K_2`$（平行経路 $`\ell_f, r_f: s(f) \to t(f)`$）の指定比較射 $`u_f \in \mathrm{Aut}_{qp}(X_{t(f)})`$ を与える。ただし射影の核

```math
G_v := \ker\bigl(\mathrm{Aut}_{qp}(X_v) \longrightarrow \mathrm{Aut}_q(pX_v)\bigr) \xhookrightarrow{\;\iota_v\;} \mathrm{Aut}_{qp}(X_v)
```

には**可換性を仮定せず**（積で記し単位元を $`1`$ とする）、各 $`u_f`$ は $`\iota_{t(f)}(G_{t(f)})`$ を中心化し（すなわちその各元と可換であり）、各 3-セル $`g \in K_3`$ の平行面書換え列対 $`\gamma_g, \gamma'_g`$ に沿う輸送比較射は $`U_{\gamma_g} = U_{\gamma'_g}`$ を満たすとする。

さらに各頂点 $`v \in K_0`$ に **Whitehead 交叉加群** $`\mathbf{G}_v = (\partial_v: H_v \to G_v, \triangleright)`$、すなわち群準同型 $`\partial_v`$ と群自己同型による左作用 $`\triangleright: G_v \times H_v \to H_v`$ であってすべての $`g \in G_v,\ \eta, \xi \in H_v`$ に対し

```math
\text{(CM1)}\quad \partial_v(g \triangleright \eta) = g\,\partial_v(\eta)\,g^{-1}, \qquad\qquad \text{(CM2: Peiffer 恒等式)}\quad \partial_v(\eta) \triangleright \xi = \eta\,\xi\,\eta^{-1}
```

を満たす組を与える。(CM2) より核 $`\Pi_{2,v} := \ker(\partial_v)`$ は常に $`H_v`$ の中心 $`Z(H_v)`$ に含まれるアーベル群であり、(CM1) より $`\mathrm{coker}(\partial_v) := G_v / \partial_v(H_v)`$ が群として定まる。各辺の強い opcartesian 因子分解 $`\iota_t(\rho_e^G(g))\widetilde{L}_e = \widetilde{L}_e\iota_s(g)`$ が定める群同型 $`\rho_e^G: G_s \xrightarrow{\sim} G_t`$ を交叉加群の同型 $`\rho_e = (\rho_e^H, \rho_e^G): \mathbf{G}_s \xrightarrow{\sim} \mathbf{G}_t`$ へ持ち上げ、各面 $`f`$ の基準欠陥 $`\delta_f \in G_{t(f)}`$（$`u_f \widetilde{L}_{\ell_f} = \iota_{t(f)}(\delta_f)\widetilde{L}_{r_f}`$）に対して $`\rho_{\ell_f}^H(\xi) = \delta_f \triangleright \rho_{r_f}^H(\xi)`$ が成り立ち、かつ固定部分 $`P`$ 上では基準操作は既に整合している（すなわちすべての固定面 $`f \in P_2`$ で $`\delta_f = 1`$ である）とする。

1-補正族 $`h = (h_e)_{e \in K_1}`$（$`L_e^h := \iota_{t(e)}(h_e)\widetilde{L}_e`$）に対し、**右交叉輸送** $`T_w(h) \in G_{t(w)}`$、**修正欠陥** $`\delta_f^h \in G_{t(f)}`$、および面書換え列 $`\gamma = ((v_k, f_k^{\varepsilon_k}, w_k))_{k=1}^m`$ に沿う 2-補正族 $`\eta = (\eta_f)_{f \in K_2}`$（$`\eta_f \in H_{t(f)}`$）の **Peiffer 書換えホロノミー** $`\mathcal{P}_\gamma^h(\eta)`$ を

```math
T_\varnothing(h) := 1, \quad T_e(h) := h_e, \quad T_{vw}(h) := T_w(h)\cdot \rho_w^G\bigl(T_v(h)\bigr), \quad \delta_f^h := T_{\ell_f}(h)\,\delta_f\,T_{r_f}(h)^{-1},
```
```math
\rho_w^{H,h}(\xi) := T_w(h) \triangleright \rho_w^H(\xi), \qquad \mathcal{P}_\gamma^h(\eta) := \rho_{w_1}^{H,h}\bigl(\eta_{f_1}^{\varepsilon_1}\bigr)\cdot \rho_{w_2}^{H,h}\bigl(\eta_{f_2}^{\varepsilon_2}\bigr)\cdots \rho_{w_m}^{H,h}\bigl(\eta_{f_m}^{\varepsilon_m}\bigr) \in H_{t(\gamma)}
```

と定める。許可範囲 $`S = S_1 \sqcup S_2 \subseteq \mathsf{E}`$ に対する**非可換修復厳密 2-groupoid** $`\mathscr{R}_S^{(2)}(K, P)`$ を、対象・1-射・2-射の組として次のように定義する：
- **対象**：① 固定・禁止条件（$`e \in P_1 \cup (\mathsf{E}_1 \setminus S_1) \implies h_e = 1`$, $`f \in P_2 \cup (\mathsf{E}_2 \setminus S_2) \implies \eta_f = 1`$）、② 面充填 $`\partial_{t(f)}(\eta_f) = \delta_f^h`$（$`\forall f \in K_2`$）、③ 3-セル Peiffer 整合 $`\mathcal{P}_{\gamma_g}^h(\eta) = \mathcal{P}_{\gamma'_g}^h(\eta)`$（$`\forall g \in K_3`$）を満たす対 $`(h, \eta)`$。
- **1-射**：頂点の再同定（第11章 定義11.4；以下**頂点 1-ゲージ**と呼ぶ）$`b_v \in G_v`$（$`v \in P_0 \implies b_v = 1`$）と辺上の **2-ゲージ** $`\beta_e \in H_{t(e)}`$（$`e \in P_1 \cup (\mathsf{E}_1 \setminus S_1) \implies \beta_e = 1`$）の対 $`(b, \beta): (h, \eta) \to (\tilde{h}, \tilde{\eta})`$, ただし $`\tilde{h}_e := \partial_{t(e)}(\beta_e) b_{t(e)} h_e \rho_e^G(b_{s(e)})^{-1}`$ とし、経路に沿う 2-ゲージ集積 $`B_w^h(b, \beta) \in H_{t(w)}`$ を再帰式
  ```math
  B_\varnothing^h(b, \beta) := 1, \qquad B_e^h(b, \beta) := \beta_e, \qquad B_{vw}^h(b, \beta) := \rho_w^{H, \tilde{h}}\bigl(B_v^h(b, \beta)\bigr) \cdot B_w^h(b, \beta)
  ```
  で定めた上で $`\tilde{\eta}_f := B_{\ell_f}^h(b, \beta)(b_{t(f)} \triangleright \eta_f) B_{r_f}^h(b, \beta)^{-1}`$（かつ $`f \in P_2 \cup (\mathsf{E}_2 \setminus S_2) \implies \tilde{\eta}_f = 1`$）とする。
- **2-射**：頂点 2-ゲージ $`\zeta_v \in H_v`$（$`v \in P_0 \implies \zeta_v = 1`$）であって、$`b'_v = \partial_v(\zeta_v) b_v`$ および $`\beta'_e = (\tilde{h}_e \triangleright \rho_e^H(\zeta_{s(e)})) \cdot \beta_e \cdot \zeta_{t(e)}^{-1}`$（$`e \in P_1 \cup (\mathsf{E}_1 \setminus S_1) \implies \beta'_e = 1`$）により $`(b, \beta) \Rightarrow (b', \beta')`$ を結ぶ変換。

また中心核局所系 $`\Pi_2^h`$（辺輸送 $`\rho_e^{H,h}|_{\Pi_{2,s(e)}}`$）に対し、$`S_2`$-範囲付き 2-コチェイン群 $`C^2_{S_2}(K, P; \Pi_2^h) := \{z \in C^2(K, P; \Pi_2^h) \mid \forall f \in \mathsf{E}_2 \setminus S_2,\ z_f = 0\}`$ からの余微分像で割った相対 3 次コホモロジー群を $`H^3_{S_2}(K, P; \Pi_2^h) := Z^3(K, P; \Pi_2^h) / d^2_h(C^2_{S_2}(K, P; \Pi_2^h))`$ と書く。

**定理2.4（非可換 Peiffer 2-アリアドネと中心拡大の線形化定理）.**
設定2.3aの下で、任意の許可範囲 $`S = S_1 \sqcup S_2 \subseteq \mathsf{E}`$ に対して次の四主張が成り立つ。

1. **（opcartesian 非可換共役関係と始点 1-ゲージの厳密相殺）** 任意の面 $`f \in K_2`$ において、基準辺の強い opcartesian 因子分解の一意性から非可換共役関係
   ```math
   \rho_{\ell_f}^G = \mathrm{Ad}_{\delta_f} \circ \rho_{r_f}^G \qquad \bigl(\mathrm{Ad}_{\delta_f}(x) := \delta_f x \delta_f^{-1}\bigr)
   ```
   が自動成立する。また任意の経路 $`w`$ で $`L_w^h = \iota_{t(w)}(T_w(h))\widetilde{L}_w`$、任意の面 $`f`$ で $`u_f L_{\ell_f}^h = \iota_{t(f)}(\delta_f^h) L_{r_f}^h`$ が成り立ち、頂点 1-ゲージ共役 $`\tilde{h}_e = b_{t(e)} h_e \rho_e^G(b_{s(e)})^{-1}`$ の下で始点成分 $`b_{s(f)}`$ は厳密に相殺して $`\delta_f^{\tilde{h}} = b_{t(f)}\,\delta_f^h\,b_{t(f)}^{-1}`$ となる。
2. **（2 段階持ち上げの必要十分条件と中心線形 Postnikov $`k`$-不変量）** 範囲条件を満たす 1-補正 $`h`$ が $`\mathscr{R}_S^{(2)}(K, P)`$ の対象 $`(h, \eta)`$ へ持ち上がる必要十分条件は、次の 2 条件がともに成り立つことである：
   - **第1段条件**：すべての $`f \in E_{0,2} \cup S_2`$ で $`\overline{\delta_f^h} = 1 \in \mathrm{coker}(\partial_{t(f)})`$ であり、かつすべての $`f \in \mathsf{E}_2 \setminus S_2`$ で $`\delta_f^h = 1 \in G_{t(f)}`$ であること；
   - **第2段条件**：範囲条件 $`\eta_f = 1`$（$`\forall f \in P_2 \cup (\mathsf{E}_2 \setminus S_2)`$）を満たす局所リフト $`\eta_f \in H_{t(f)}`$（$`\partial_{t(f)}(\eta_f) = \delta_f^h`$）から定まる各 3-セル $`g \in K_3`$ の Peiffer 不整合
     ```math
     \mathcal{O}_g^h(\eta) := \mathcal{P}_{\gamma_g}^h(\eta) \cdot \mathcal{P}_{\gamma'_g}^h(\eta)^{-1} \in \Pi_{2, t(g)} \subseteq Z(H_{t(g)})
     ```
     について、平坦な中心アーベル局所系 $`\Pi_2^h`$ 係数の線形相対コホモロジー群における **Postnikov $`k`$-不変量** $`\mathfrak{k}_{2,S}([h]) := [(\mathcal{O}_g^h(\eta))_{g \in K_3}] \in H^3_{S_2}(K, P; \Pi_2^h)`$ が零となること。
   ここで $`\mathfrak{k}_{2,S}([h])`$ は範囲条件を満たすリフト $`\eta`$ の選び方に依存しない。また禁止面上で $`B_{\ell_f}^h(b,\beta) = B_{r_f}^h(b,\beta)`$ を保つ任意の 1-射 $`(b, \beta)`$（特にすべての頂点 1-ゲージ $`(b, 1)`$、および $`S_2 = \mathsf{E}_2`$ のときはすべての $`(b, \beta)`$）の下で、標準同型 $`b \triangleright (-)`$ により整合的に変換される。
3. **（中心拡大下の単一可換コホモロジーへの帰着 —— 問題12.12の交叉加群帰着）** 各頂点で $`1 \to \Pi_{2,v} \to H_v \xrightarrow{\partial_v} G_v \to 1`$ が全射（したがって中心拡大）であり、かつ $`S_2 = \mathsf{E}_2`$ のとき、局所系 $`\Pi_2^h = \Pi_2`$ は $`h`$ に一切依存せず、すべての許容 $`h \in C^1_{S_1}(K, P; G)`$ に対して $`\mathfrak{k}_{2, \mathsf{E}_2}([h]) = \mathfrak{k}_{2, \mathsf{E}_2}([1]) \in H^3(K, P; \Pi_2)`$ が一致し、非可換 2-修復の存在は単一のねじれなし線形可換コホモロジー類 $`\mathfrak{k}_{2, \mathsf{E}_2}([1]) = 0`$ と必要十分に同値となる。
4. **（印付き引き戻しとの整合）** Duskin 2-神経 $`N\mathscr{R}_{\mathsf{E}}^{(2)}(K, P) \twoheadrightarrow N\mathscr{R}_{\mathsf{E}}^{(2)}(\overline{\mathsf{E}}, P \cap \overline{\mathsf{E}})`$ は Kan ファイブレーションであり、すべての $`S \subseteq \mathsf{E}`$ に対し定理2.3 主張 2 のホモトピー引き戻し復元が非可換 2-groupoid でもそのまま成立する。

**証明.**
**主張 1：** 任意の $`a \in G_{s(f)}`$ に対し、$`\iota_{t(f)}(\rho_{\ell_f}^G(a))\widetilde{L}_{\ell_f} = \widetilde{L}_{\ell_f}\iota_{s(f)}(a)`$ の両辺に左から $`u_f`$ を掛け、$`u_f`$ が $`\iota_{t(f)}(G_{t(f)})`$ を中心化することおよび $`u_f\widetilde{L}_{\ell_f} = \iota_{t(f)}(\delta_f)\widetilde{L}_{r_f}`$ を用いると、

```math
\iota_{t(f)}\bigl(\rho_{\ell_f}^G(a)\delta_f\bigr)\widetilde{L}_{r_f} = \iota_{t(f)}\bigl(\rho_{\ell_f}^G(a)\bigr) u_f \widetilde{L}_{\ell_f} = u_f \widetilde{L}_{\ell_f} \iota_{s(f)}(a) = \iota_{t(f)}(\delta_f)\widetilde{L}_{r_f}\iota_{s(f)}(a) = \iota_{t(f)}\bigl(\delta_f \rho_{r_f}^G(a)\bigr)\widetilde{L}_{r_f}
```

を得る。$`\widetilde{L}_{r_f}`$ の強い opcartesian 因子分解の一意性から $`\rho_{\ell_f}^G(a)\delta_f = \delta_f \rho_{r_f}^G(a)`$、すなわち $`\rho_{\ell_f}^G = \mathrm{Ad}_{\delta_f} \circ \rho_{r_f}^G`$ が従う。経路長に関する帰納法で $`L_{vw}^h = L_w^h L_v^h = \iota(T_w(h))\widetilde{L}_w\iota(T_v(h))\widetilde{L}_v = \iota(T_w(h)\rho_w^G(T_v(h)))\widetilde{L}_{vw} = \iota(T_{vw}(h))\widetilde{L}_{vw}`$ が成り立ち、$`u_f`$ の中心化条件から $`u_f L_{\ell_f}^h = \iota(T_{\ell_f}(h)\delta_f T_{r_f}(h)^{-1}) L_{r_f}^h = \iota(\delta_f^h) L_{r_f}^h`$ を得る。さらに $`\tilde{h}_e = b_t h_e \rho_e^G(b_s)^{-1}`$ では $`T_w(\tilde{h}) = b_{t(w)} T_w(h) \rho_w^G(b_{s(w)})^{-1}`$ となるため、$`\rho_{\ell_f}^G(b_{s(f)}^{-1})\delta_f = \delta_f \rho_{r_f}^G(b_{s(f)}^{-1})`$ を代入すれば

```math
\delta_f^{\tilde{h}} = \bigl(b_{t(f)} T_{\ell_f}(h)\rho_{\ell_f}^G(b_{s(f)}^{-1})\bigr)\,\delta_f\,\bigl(\rho_{r_f}^G(b_{s(f)}) T_{r_f}(h)^{-1} b_{t(f)}^{-1}\bigr) = b_{t(f)} T_{\ell_f}(h)\,\delta_f\,T_{r_f}(h)^{-1} b_{t(f)}^{-1} = b_{t(f)}\,\delta_f^h\,b_{t(f)}^{-1}
```

と始点 1-ゲージ $`b_{s(f)}`$ が厳密に相殺する。

**主張 2：** 第 1 段条件の下で局所リフト $`\partial_{t(f)}(\eta_f) = \delta_f^h`$ を選ぶ。任意の $`z \in \Pi_{2, s(f)} \subseteq Z(H_{s(f)})`$ に対し、Peiffer 恒等式 (CM2) から $`\rho_{\ell_f}^{H,h}(z) = (\delta_f^h T_{r_f}(h)) \triangleright \rho_{r_f}^H(z) = \partial_{t(f)}(\eta_f) \triangleright \rho_{r_f}^{H,h}(z) = \eta_f \rho_{r_f}^{H,h}(z) \eta_f^{-1} = \rho_{r_f}^{H,h}(z)`$ が成り立つため $`\Pi_2^h`$ は平坦なアーベル局所系をなす。また第11章 補題11.3 と同様、後経路輸送比較射 $`U_{w,f}`$ は $`G_{t(w)}`$ を中心化するため $`U_\gamma L_{p_{\mathrm{in}}}^h = \iota(\partial_{t(g)}(\mathcal{P}_\gamma^h(\eta))) L_{p_{\mathrm{out}}}^h`$ となり、$`U_{\gamma_g} = U_{\gamma'_g}`$ と強い opcartesian 性から $`\partial_{t(g)}(\mathcal{O}_g^h(\eta)) = 1`$、すなわち $`\mathcal{O}_g^h(\eta) \in \Pi_{2, t(g)} \subseteq Z(H_{t(g)})`$ が従う。

別のリフト $`\eta'_f = z_f \cdot \eta_f`$（$`z \in C^2_{S_2}(K, P; \Pi_2^h)`$）を取ると、中心因子のみを外側へ括り出せて加法表記で $`\mathcal{O}_g^h(z \cdot \eta) = (d^2_h z)_g + \mathcal{O}_g^h(\eta)`$ となるため、剰余類 $`\mathfrak{k}_{2,S}([h]) \in H^3_{S_2}(K, P; \Pi_2^h)`$ はリフトの選び方によらず確定し、その消滅が大域解存在と必要十分同値となる。1-射 $`(b, \beta)`$ に対しても隣接する中間経路の $`B^h`$ 因子が望遠鏡和の要領で相殺して $`\mathcal{O}_g^{\tilde{h}}(\tilde{\eta}) = b_{t(g)} \triangleright \mathcal{O}_g^h(\eta)`$ となる。

**主張 3・4：** $`\partial_v`$ が全射ならば任意の $`g = \partial_v(\tilde{g}) \in G_v`$ と $`z \in \Pi_{2,v} \subseteq Z(H_v)`$ について (CM2) より $`g \triangleright z = \tilde{g} z \tilde{g}^{-1} = z`$ となって作用が自明化され、さらに任意の許容 $`h`$ に対して $`\partial_{t(e)}(\beta_e) = h_e`$ なる辺 2-ゲージ $`(1, \beta): 1 \to h`$ が存在するため $`\mathfrak{k}_{2, \mathsf{E}_2}([h]) = \mathfrak{k}_{2, \mathsf{E}_2}([1])`$ を得る。主張 4 の Duskin 2-神経のホーン充填も外部セル上の単位元延長 $`(1, 1)`$, $`\zeta = 1`$ と共変更新により定理2.3 と同様に示される。□

**例2.4a（位数 8 の非可換二面体群 $`D_4`$ 上の Peiffer 2-アリアドネの手計算検証）.**
$`G = D_4 = \langle r, s \mid r^4 = s^2 = 1,\ srs = r^{-1} \rangle`$、$`H = \mathbb{Z}/4\mathbb{Z} = \langle \tilde{r} \mid \tilde{r}^4 = 1 \rangle`$ に $`\partial(\tilde{r}^k) := r^{2k}`$、$`r \triangleright \tilde{r} := \tilde{r}`$、$`s \triangleright \tilde{r} := \tilde{r}^{-1}`$ を与えると Whitehead 交叉加群をなし、$`\Pi_2 = \{1, \tilde{r}^2\} \cong \mathbb{Z}/2\mathbb{Z}`$、$`\mathrm{coker}(\partial) = D_4 / \{1, r^2\} \cong \mathbb{F}_2^2`$ となる。単一固定頂点 $`K_0 = P_0 = \{v\}`$、2 本の固定ループ辺 $`K_1 = P_1 = \{e_r, e_s\}`$（$`\widetilde{L}_{e_r} = r,\ \widetilde{L}_{e_s} = s`$；$`h = (1, 1)`$ 固定）、2 個の候補面 $`\mathsf{E}_2 = \{f_1, f_2\}`$（$`u_{f_i} = 1`$）、1 個の 3-セル $`K_3 = \{g\}`$ を次のように取る：
1. **交換子面 $`f_1`$**：$`\ell_{f_1} := e_r^3 e_s e_r e_s`$, $`r_{f_1} := \varnothing`$ と置くと、基準合成は $`\widetilde{L}_{\ell_{f_1}} = s \cdot r \cdot s \cdot r^3 = r^{-1}r^3 = r^2`$ より $`\delta_{f_1} = r^2 \neq 1`$ である。1-切断アリアドネでは全辺固定ゆえ不能となるが、2-アリアドネでは $`\overline{\delta_{f_1}} = 1 \in \mathrm{coker}(\partial)`$ より第 1 段障害が消え、2-補正（面リフト）$`\eta_{f_1} \in \{\tilde{r}, \tilde{r}^3\}`$ で充填される。
2. **反転通過面 $`f_2`$ と並列書換え 3-セル $`g`$**：$`\ell_{f_2} := e_s \ell_{f_1}`$, $`r_{f_2} := \ell_{f_1} e_s`$ と置くと $`r^2 \in Z(D_4)`$ より $`\delta_{f_2} = 1`$ である。始経路 $`e_s \ell_{f_1}`$ から終経路 $`e_s`$ への平行書換え列 $`\gamma_g: e_s \ell_{f_1} \xrightarrow{(\varnothing, +f_2, \varnothing)} \ell_{f_1} e_s \xrightarrow{(\varnothing, +f_1, e_s)} e_s`$ と $`\gamma'_g: e_s \ell_{f_1} \xrightarrow{(e_s, +f_1, \varnothing)} e_s`$ を結ぶ 3-セル $`g`$ では、$`\mathcal{P}_{\gamma_g}(\eta) = \eta_{f_2}\cdot(s \triangleright \eta_{f_1})`$, $`\mathcal{P}_{\gamma'_g}(\eta) = \eta_{f_1}`$ となる。
   - 範囲 $`S = \{f_1\}`$（$`\eta_{f_2} = 1`$ 凍結）では、1-切断商 $`\mathbb{F}_2^2`$ に射影すると見えない偶奇不整合が $`\mathcal{O}_g(1, \tilde{r}^{\pm 1}) = \tilde{r}^{\mp 1}\tilde{r}^{\mp 1} = \tilde{r}^2 \neq 1 \in \Pi_2`$、すなわち $`\mathfrak{k}_{2, \{f_1\}}([1]) = [\tilde{r}^2] \neq 0 \in H^3_{\{f_1\}}(K, P; \Pi_2) \cong \mathbb{Z}/2\mathbb{Z}`$ として捕捉される。
   - 範囲 $`S' = \{f_1, f_2\}`$ を開けば、中心核補正 $`\eta_{f_2} = \tilde{r}^2 \in \Pi_2`$（$`\partial(\tilde{r}^2) = 1 = \delta_{f_2}`$）により $`\mathcal{O}_g(\tilde{r}^2, \tilde{r}) = \tilde{r}^4 = 1`$ となって大域 2-修復が構成される。

---

### 2.4 Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則と同型類次元の逆転現象（問題21.10の高次線形・Postnikov 族）

**定理2.5（Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則と 2 段適応的問い合わせ数の上界）.**
整数 $`n \ge 1`$ を固定する。

1. **（体上の $`(n+2)`$ 項ホモトピー・問い合わせ保存則）** 体 $`k`$ 上の有限次元 $`n`$-切断 Dold–Kan 修復複体の対 $`\mathcal{T}_S^\bullet \subseteq \mathcal{T}_{\mathsf{E}}^\bullet`$（次数 $`-(n-1) \le q \le 2`$, $`\mathcal{T}_S^2 = \mathcal{T}_{\mathsf{E}}^2`$）と可解基準欠陥 $`\delta_0 \in \mathrm{im}\,D_S^1`$ を固定し、未知欠陥が $`\delta \in -\delta_0 + \mathrm{im}\,D_{\mathsf{E}}^1`$ 全体を動くとする。$`\delta + \delta_0`$ 上のすべての $`k`$-線形汎関数評価を単位費用 $`1`$ の問い合わせとして許すとき、修復存在可否 $`\mathscr{R}_S^{(n)}(\delta) \neq \varnothing`$ を判定する適応的決定木の最適な最悪時問い合わせ数は $`m_{\mathrm{dec}}(S) = \dim_k(\mathrm{im}\,D_{\mathsf{E}}^1 / \mathrm{im}\,D_S^1)`$ で与えられ、全ホモトピー群 $`\pi_j(\mathscr{R}_S^{(n)}(-\delta_0), x_0) \cong H^{1-j}(\mathcal{T}_S^\bullet)`$（$`0 \le j \le n`$）との間に次の **$`(n+2)`$ 項厳密保存則**が成り立つ：
   ```math
   m_{\mathrm{dec}}(S) \;+\; \sum_{j=0}^{n} (-1)^j \Bigl(\dim_k \pi_j\bigl(\mathscr{R}_{\mathsf{E}}^{(n)}\bigr) - \dim_k \pi_j\bigl(\mathscr{R}_S^{(n)}\bigr)\Bigr) \;=\; \sum_{r=0}^{n} (-1)^r \dim_k\bigl(\mathcal{T}_{\mathsf{E}}^{1-r} / \mathcal{T}_S^{1-r}\bigr).
   ```
2. **（有限アーベル複体における $`(n+2)`$ 因子位数乗積保存則）** $`\mathcal{T}_S^\bullet \subseteq \mathcal{T}_{\mathsf{E}}^\bullet`$ が有限アーベル群の複体対（$`\mathcal{T}_S^2 = \mathcal{T}_{\mathsf{E}}^2`$, $`\delta_0 \in \mathrm{im}\,D_S^1`$）であるとき、次の厳密乗積等式が成り立つ：
   ```math
   \left|\frac{\mathrm{im}\,D_{\mathsf{E}}^1}{\mathrm{im}\,D_S^1}\right| \cdot \prod_{j=0}^{n} \left(\frac{\bigl|\pi_j(\mathscr{R}_{\mathsf{E}}^{(n)})\bigr|}{\bigl|\pi_j(\mathscr{R}_S^{(n)})\bigr|}\right)^{(-1)^j} \;=\; \prod_{r=0}^{n} \Bigl|\mathcal{T}_{\mathsf{E}}^{1-r} / \mathcal{T}_S^{1-r}\Bigr|^{(-1)^r}.
   ```
3. **（2 段 Postnikov 族の適応的問い合わせ数の上界と静的下界からの分離）** 定理2.4 の 2 段 Postnikov 修復族が未知入力対 $`v = (v^{(1)}, v^{(2)}) \in F^{(1)} \times F^{(2)}`$ で添字付けられ、第 1 段条件を満たす 1-補正の許容同型類集合を $`\Pi_0^{(1)}(S, v^{(1)})`$、第 1 段の可否判定と同型類出力の最適な最悪時問い合わせ数を $`m_{\mathrm{num}}^{(1)}(S)`$、固定同型類 $`[h] \in \Pi_0^{(1)}(S, v^{(1)})`$ 下の第 2 段 $`k`$-不変量零判定の最適な最悪時問い合わせ数を $`m_{\mathrm{dec}}^{(2)}(S; [h])`$ とする。
   このとき修復存在可否 $`\mathscr{R}_S^{(2)} \neq \varnothing`$ を判定する適応的決定木の最適な最悪時問い合わせ数 $`m_{\mathrm{adapt}}(S)`$ は、第 1 段許容同型類が一意（$`\lvert\Pi_0^{(1)}(S, v^{(1)})\rvert \le 1`$）ならば任意の許容問い合わせ族に対して
   ```math
   m_{\mathrm{adapt}}(S) \;\le\; m_{\mathrm{num}}^{(1)}(S) \;+\; \max_{[h]} m_{\mathrm{dec}}^{(2)}(S; [h]),
   ```
   一般の有限 $`\Pi_0^{(1)}`$ では $`m_{\mathrm{adapt}}(S) \le m_{\mathrm{num}}^{(1)}(S) + \max_{v^{(1)}} \sum_{[h] \in \Pi_0^{(1)}(S, v^{(1)})} m_{\mathrm{dec}}^{(2)}(S; [h])`$ を満たす。なお全射中心拡大かつ $`S_2 = \mathsf{E}_2`$ の場合は定理2.4(3) により $`\lvert\Pi_0^{(1)}(S, v^{(1)})\rvert \le 1`$ が常に成り立つ。特に任意の整数 $`M \ge 2`$ に対し、全入力で $`\lvert\Pi_0^{(1)}(S, v^{(1)})\rvert = 1`$ かつ $`m_{\mathrm{adapt}}(S) = 2 < M + 1 = m_{\mathrm{stat}}(S)`$ となる設定2.3aの有限 2 段 Postnikov 修復族が存在する。

**証明.**
**主張 1・2：** $`w := \delta + \delta_0 \in \mathrm{im}\,D_{\mathsf{E}}^1`$ と置くと可解条件は $`w \in \mathrm{im}\,D_S^1`$ である。深さ $`m`$ の任意の適応決定木において零入力 $`w = 0`$ の受理枝で評価された線形汎関数 $`\lambda_1, \dots, \lambda_{m'}`$（$`m' \le m`$）の共通核 $`W_0 = \bigcap_{i=1}^{m'} \ker\lambda_i`$ は全元が $`w = 0`$ と同じ葉へ到達するため $`W_0 \subseteq \mathrm{im}\,D_S^1`$ を満たし、余次元比較より $`m \ge m' \ge \dim_k(\mathrm{im}\,D_{\mathsf{E}}^1 / \mathrm{im}\,D_S^1)`$ を得る（商の双対基底の静的評価が等号を達成する）。

右端を像に置き換えた二つの有界複体 $`0 \to \mathcal{T}_{\mathsf{E}}^{-(n-1)} \to \cdots \to \mathcal{T}_{\mathsf{E}}^1 \to \mathrm{im}\,D_{\mathsf{E}}^1 \to 0`$ と $`0 \to \mathcal{T}_S^{-(n-1)} \to \cdots \to \mathcal{T}_S^1 \to \mathrm{im}\,D_S^1 \to 0`$ に Euler–Poincaré の交代次元公式（有限アーベル複体では準同型定理 $`\lvert C^q\rvert = \lvert\ker D^q\rvert\cdot\lvert\mathrm{im}\,D^q\rvert`$ の交代乗積公式）を適用して両式の差（商）を取り、$`\dim_k H^{1-j}(\mathcal{T}_S^\bullet) = \dim_k \pi_j(\mathscr{R}_S^{(n)})`$ を代入すれば主張 1, 2 を得る。

**主張 3：** 先に $`v^{(1)}`$ に最大 $`m_{\mathrm{num}}^{(1)}(S)`$ 回問い合わせ、不能なら即停止し、可解なら得られた $`\Pi_0^{(1)}(S, v^{(1)})`$ の各同型類 $`[h]`$ に対する第 2 段決定木のみを適応的に実行することで主張の上界を得る。特に全射中心拡大かつ $`S_2 = \mathsf{E}_2`$ のときは定理2.4(3) より任意の許容 $`h`$ が辺 2-ゲージ $`(1, \beta)`$ で $`[1]`$ に同型となるため、$`\Pi_0^{(1)} \subseteq \{[1]\}`$ かつ $`\mathfrak{k}_{2,\mathsf{E}_2}([h]) = \mathfrak{k}_{2,\mathsf{E}_2}([1])`$ が一致して一意条件に帰着する。

分離例として、例2.4aの二面体交叉加群の $`M`$ 重直積に座標巡回シフト半直積を掛けた群 $`G'_M := (D_4)^M \rtimes (\mathbb{Z}/M\mathbb{Z})`$（積 $`((d_i)_i, k)\cdot((d'_i)_i, k') := ((d_i d'_{(i-k)\bmod M})_i,\, (k+k')\bmod M)`$）と $`H'_M := (\mathbb{Z}/4\mathbb{Z})^M = \prod_{i=0}^{M-1}\langle\tilde{r}_i\rangle`$ を取り、$`\partial(\tilde{r}_0^{a_0},\dots,\tilde{r}_{M-1}^{a_{M-1}}) := ((r_0^{2a_0},\dots,r_{M-1}^{2a_{M-1}}), 0)`$ および左作用 $`((d_i)_i, k) \triangleright (\tilde{x}_i)_i := (d_i \triangleright \tilde{x}_{(i-k)\bmod M})_i`$（各成分で $`r_i \triangleright \tilde{r}_i = \tilde{r}_i,\ s_i \triangleright \tilde{r}_i = \tilde{r}_i^{-1}`$）を定める。

$`r_i^2 \in Z(D_4)`$ よりこれは設定2.3aの Whitehead 交叉加群（核 $`\Pi_2 = \{(\tilde{r}_0^{2z_0},\dots) \mid z_i \in \{0,1\}\} \cong (\mathbb{Z}/2\mathbb{Z})^M`$）をなし、$`\mathcal{B} = \mathcal{D} = *,\ \mathcal{E} = BG'_M`$ 上で $`\rho_e = (\widetilde{L}_e \triangleright -,\, \mathrm{Ad}_{\widetilde{L}_e})`$ かつ**すべての面で $`u_f = 1`$** と置けば、設定2.3aの全公理（$`u_f`$ の中心化、$`\delta_f = \widetilde{L}_{\ell_f}\widetilde{L}_{r_f}^{-1}`$、$`\rho_{\ell_f}^H(\xi) = \delta_f \triangleright \rho_{r_f}^H(\xi)`$）が自動成立する。

未知入力を $`v = (v^{(1)}, v^{(2)}) \in (\mathbb{Z}/M\mathbb{Z}) \times \{0,1\}^M`$ とし、単一固定頂点 $`K_0 = P_0 = \{v_0\}`$ 上に固定辺 $`P_1 = \{e_{\mathrm{rot}}, e_{r,0}, e_{s,0}, e_{\mathrm{flip}}\}`$（$`\widetilde{L}_{e_{\mathrm{rot}}} = ((1,\dots,1), v^{(1)})`$, $`\widetilde{L}_{e_{r,0}} = ((r_0,1,\dots,1), 0)`$, $`\widetilde{L}_{e_{s,0}} = ((s_0,1,\dots,1), 0)`$, $`\widetilde{L}_{e_{\mathrm{flip}}} = ((s_0^{v^{(2)}_0},\dots,s_{M-1}^{v^{(2)}_{M-1}}), 0)`$）と候補辺 $`S_1 = \mathsf{E}_1 = \{e_1, e_2\}`$（$`\widetilde{L}_{e_1} = \widetilde{L}_{e_2} = 1`$）、$`S_2 = \varnothing`$ を置く。

常時許容面 $`E_{0,2} = \{f_1: \ell_{f_1} \Rightarrow \varnothing\}`$（$`\ell_{f_1} := e_{r,0}^3 e_{s,0} e_{r,0} e_{s,0}`$, $`\delta_{f_1} = ((r_0^2,1,\dots,1), 0)`$）に加え、経路 $`w_{\mathrm{sh}} := e_2 \ell_{f_1} e_1`$ を用いて 4 枚の禁止候補面 $`\mathsf{E}_2 = \{f_{\mathrm{rot}}: e_1 \Rightarrow e_{\mathrm{rot}},\ f_{\mathrm{inv}}: e_2 e_1 \Rightarrow \varnothing,\ f_2: e_{\mathrm{flip}} w_{\mathrm{sh}} \Rightarrow w_{\mathrm{sh}} e_{\mathrm{flip}},\ f_3: e_2 e_1 e_{\mathrm{flip}} \Rightarrow e_{\mathrm{flip}} e_2 e_1\}`$ を置く。

第 1 段条件 $`\delta_{f_{\mathrm{rot}}}^h = \delta_{f_{\mathrm{inv}}}^h = 1`$ は $`h_{e_1} = ((1,\dots,1), v^{(1)}),\ h_{e_2} = ((1,\dots,1), -v^{(1)})`$ を一意に強制し、このとき $`L_{w_{\mathrm{sh}}}^h = ((1,\dots,r_{v^{(1)}}^2,\dots,1), 0) \in Z((D_4)^M)\times\{0\}`$ かつ $`L_{e_2 e_1}^h = 1`$ より $`\delta_{f_2}^h = \delta_{f_3}^h = 1`$ も自動成立して $`\lvert\Pi_0^{(1)}(S, v^{(1)})\rvert = 1`$ となる。

始経路 $`e_{\mathrm{flip}} w_{\mathrm{sh}}`$ から終経路 $`e_{\mathrm{flip}} e_2 e_1`$ への平行書換え列 $`\gamma_g = ((\varnothing, +f_2, \varnothing), (e_2, +f_1, e_1 e_{\mathrm{flip}}), (\varnothing, +f_3, \varnothing))`$ と $`\gamma'_g = ((e_{\mathrm{flip}} e_2, +f_1, e_1))`$ を結ぶ 3-セル $`g`$ において、$`\eta_{f_2} = \eta_{f_3} = 1`$ と $`\delta_{f_1}^h`$ の任意の局所リフト $`\eta_{f_1} = (\tilde{r}_0^{\varepsilon_0}, \tilde{r}_1^{2z_1}, \dots, \tilde{r}_{M-1}^{2z_{M-1}})`$（$`\varepsilon_0 \in \{1,3\},\ z_j \in \{0,1\}`$）を取る。

$`\rho_w^{H,h}(\xi) = L_w^h \triangleright \xi`$ と $`-2 \equiv 2 \pmod 4`$ から全 $`z_j`$ が相殺し、Peiffer 不整合はリフト選択によらず第 $`v^{(1)}`$ 成分のみが $`\tilde{r}_{v^{(1)}}^{2 v^{(2)}_{v^{(1)}}}`$ となる元 $`\mathcal{O}_g^h(\eta) = (1,\dots,\tilde{r}_{v^{(1)}}^{2 v^{(2)}_{v^{(1)}}},\dots,1) \in \Pi_2`$（$`C^2_{S_2} = 0`$ ゆえ零化 $`\iff v^{(2)}_{v^{(1)}} = 0`$）を与える。

したがって座標読取り問い合わせ族（$`v^{(1)}`$ と各 $`v^{(2)}_i`$ の計 $`M+1`$ 個）に対し、適応手続きは $`v^{(1)}`$ に続き $`v^{(2)}_{v^{(1)}}`$ のみを読む $`m_{\mathrm{adapt}}(S) = 2`$ 回で完結する一方、$`M`$ 個以下の任意の静的問い合わせ部分集合は未読座標上で可解入力と不能入力を識別できず $`m_{\mathrm{stat}}(S) = M + 1`$ が不可欠となる。□

**例2.5a（$`n = 2`$ における辺 2-ゲージ凍結と同型類次元の逆転 $`\Delta\dim_k \pi_0 = -1 < 0`$ の最小手計算検証）.**
$`n = 1`$（定理21.17）では常に $`\Delta\dim_k \pi_0 \ge 0`$ であったが、$`n = 2`$ では候補辺の凍結が辺上の 2-ゲージも同時に凍結するため同型同一視が切れて同型類次元が真に増える逆転が起こる。任意の体 $`k`$（有限体 $`\mathbb{F}_q`$ を含む）上で $`K_0 = P_0 = \{v\}`$、候補ループ辺 $`K_1 = \mathsf{E}_1 = \{e: v \to v\}`$、常時許容面 $`K_2 = E_{0,2} = \{f\}`$（$`\ell_f = e,\ r_f = \varnothing`$）、$`K_{\ge 3} = \varnothing`$、内部複体 $`\mathcal{A}_v^\bullet = [k \xrightarrow{0} k]`$（次数 $`-1, 0`$）、$`\rho_e = \mathrm{id}`$, $`\delta_0 = 0`$ を取る。
- **無制限範囲 $`S = \mathsf{E} = \{e\}`$**：$`\mathcal{T}_{\mathsf{E}}^{-1} = 0`$, $`\mathcal{T}_{\mathsf{E}}^0 = k_\beta`$, $`\mathcal{T}_{\mathsf{E}}^1 = k_h \oplus k_\eta`$, $`\mathcal{T}_{\mathsf{E}}^2 = k_\delta`$ であり、$`D_{\mathsf{E}}^0(\beta) = (0, \beta)^\top`$, $`D_{\mathsf{E}}^1(h, \eta) = h`$ となるため全ホモトピー群は $`\dim_k \pi_j(\mathscr{R}_{\mathsf{E}}^{(2)}) = 0`$（$`j=0,1,2`$）である。
- **凍結範囲 $`S = \varnothing`$**：辺 $`e`$ 上で $`h = 0`$ かつ $`\beta = 0`$ が課される一方、常時許容面 $`f`$ の $`\eta \in k`$ が残るため $`\mathcal{T}_\varnothing^{-1} = \mathcal{T}_\varnothing^0 = 0`$, $`\mathcal{T}_\varnothing^1 = k_\eta`$, $`\mathcal{T}_\varnothing^2 = k_\delta`$（全微分 $`0`$）となる。ゆえに $`\dim_k \pi_0(\mathscr{R}_\varnothing^{(2)}) = 1`$, $`\pi_1 = \pi_2 = 0`$, $`m_{\mathrm{dec}}(\varnothing) = 1`$ となり、**$`\Delta\dim_k \pi_0 = 0 - 1 = -1 < 0`$** が生じる。

| 4 項保存則の各項 | 計算式 | 次元値 | $`k = \mathbb{F}_q`$ 上の位数因子 |
| --- | --- | ---: | ---: |
| $`m_{\mathrm{dec}}(\varnothing)`$（最小判定問い合わせ数） | $`\dim_k(\mathrm{im}\,D_{\mathsf{E}}^1 / \mathrm{im}\,D_\varnothing^1) = 1 - 0`$ | $`+1`$ | $`q^{+1}`$ |
| $`+(-1)^0 \Delta\dim_k \pi_0`$（同型類変化） | $`+(0 - 1)`$ | $`-1`$ | $`q^{-1}`$ |
| $`+(-1)^1 \Delta\dim_k \pi_1 + (-1)^2 \Delta\dim_k \pi_2`$ | $`-(0 - 0) + (0 - 0)`$ | $`0`$ | $`1`$ |
| **左辺合計 / 総積** | $`1 + (-1) + 0`$ | **$`0`$** | **$`q \cdot q^{-1} = 1`$** |
| 右辺 $`\sum_{r=0}^2 (-1)^r \dim_k(\mathcal{T}_{\mathsf{E}}^{1-r}/\mathcal{T}_\varnothing^{1-r})`$ | $`(2-1) - (1-0) + (0-0)`$ | **$`0`$** | **$`q^{+1}\cdot q^{-1}\cdot 1 = 1`$** |

---

### 2.5 無限小接 Dold–Kan 比較と導来スタックの特異点における 4 項補償則

**設定2.5a（範囲制限された導来実現スタックと相対接複体）.**
任意の可換環 $`R`$ 上の滑らかな仕様基底スキーム $`\mathcal{L}`$、$`\mathcal{L}`$ 上滑らかな相対次元 $`N_{\mathsf{E}}`$ の周囲アフィンスキーム $`U_{\mathsf{E}} \to \mathcal{L}`$、および許可範囲 $`S \subseteq \mathsf{E}`$ に対し $`N_{\mathrm{froz}}(S) := \lvert\mathsf{E} \setminus S\rvert`$ 個の禁止候補座標を基準切断に凍結した滑らかな閉部分スキーム $`\iota_S: U_S \hookrightarrow U_{\mathsf{E}}`$ を取る。

有限階数 $`m`$ の自由束 $`V \to U_{\mathsf{E}}`$ の Law 切断 $`F: U_{\mathsf{E}} \to V`$ の導来零点軌跡を $`\mathbb{R}X_{\mathsf{E}} := \mathbb{R}Z(F)`$、範囲制限された導来零点軌跡を $`\mathbb{R}X_S := \mathbb{R}Z(F|_{U_S}) \simeq U_S \times^h_{U_{\mathsf{E}}} \mathbb{R}X_{\mathsf{E}}`$ とする。$`R`$ 上滑らかな群スキーム $`G_{\mathsf{E}}`$（および $`U_S`$ を保つ滑らかな閉部分群スキーム $`G_S \subseteq G_{\mathsf{E}}`$）による商導来 Artin スタックを $`\mathbb{R}\mathcal{M}_{\mathsf{E}} := [\mathbb{R}X_{\mathsf{E}} / G_{\mathsf{E}}] \to \mathcal{L}`$, $`\mathbb{R}\mathcal{M}_S := [\mathbb{R}X_S / G_S] \to \mathcal{L}`$ と定める。

点 $`x \in X_S(R)`$ において無限小軌道写像 $`a_x: \mathfrak{g}_{\mathsf{E},x} \to T_x(U_{\mathsf{E}}/\mathcal{L})`$ は範囲保存引き戻し条件 $`\mathfrak{g}_{S,x} = a_x^{-1}(T_x(U_S/\mathcal{L}))`$ を満たすとし、$`J_{\mathsf{E},x} := dF_x`$, $`J_{S,x} := J_{\mathsf{E},x}|_{T_x(U_S/\mathcal{L})}`$ と書く。

**定理2.6（無限小接 Dold–Kan 比較と特異点における 4 項補償則）.**
設定2.5aの下で、点 $`x \in X_S(R)`$ に対して次が成り立つ。

1. **（無限小接 Dold–Kan 同定）** 相対余接複体の引き戻し双対である**相対接複体**
   ```math
   \mathbb{T}_{S, x} := \bigl(\mathbf{L}x^*\mathbb{L}_{\mathbb{R}\mathcal{M}_S / \mathcal{L}}\bigr)^\vee \simeq \Bigl[\mathfrak{g}_{S, x} \xrightarrow{\;a_{S, x}\;} T_x(U_S / \mathcal{L}) \xrightarrow{\;J_{S, x}\;} V_x\Bigr] \qquad (\text{コホモロジー次数 }-1, 0, 1)
   ```
   のシフト $`\mathbb{T}_{S,x}[-1]`$ は設定2.1 の $`n = 1`$ Dold–Kan 修復複体をなし、任意の平方零要求変形 $`\ell_\varepsilon \in \mathcal{L}(R[\varepsilon]/(\varepsilon^2))`$（誘導欠陥 $`\delta_{\ell_\varepsilon} \in V_x`$）に対する持ち上げホモトピーファイバー 1-groupoid は $`\mathrm{MC}_\bullet(\mathbb{T}_{S,x}[-1], -\delta_{\ell_\varepsilon})`$ と同値である。
2. **（任意基礎環 $`R`$ 上の標準 4 項完全列）** $`H^{-1}(\mathbb{T}_{S,x}) \xrightarrow{\sim} H^{-1}(\mathbb{T}_{\mathsf{E},x})`$ とともに、相対範囲障害群 $`\mathcal{K}^1_S(x) := \ker(H^1(\mathbb{T}_{S,x}) \twoheadrightarrow H^1(\mathbb{T}_{\mathsf{E},x})) \cong \mathrm{im}(J_{\mathsf{E},x}) / \mathrm{im}(J_{S,x})`$ への標準 4 項完全列
   ```math
   0 \longrightarrow H^0(\mathbb{T}_{S,x}) \longrightarrow H^0(\mathbb{T}_{\mathsf{E},x}) \longrightarrow \frac{T_x(U_{\mathsf{E}}/\mathcal{L})}{T_x(U_S/\mathcal{L}) + \mathrm{im}(a_x)} \xrightarrow{\;\partial_S\;} \mathcal{K}^1_S(x) \longrightarrow 0
   ```
   が任意の可換環 $`R`$ 上で成立する。
3. **（体上の導来 4 項保存則と凍結で生じる特異点での $`+r_S`$ 補償則）** $`R = k`$ が体であり、未知欠陥が $`\mathrm{im}(J_{\mathsf{E},x})`$ 全体を動くとき、一次持ち上げ可否判定の最適な最悪時問い合わせ数 $`m_{\mathrm{dec}}^{\mathrm{der}}(S, x) = \dim_k \mathcal{K}^1_S(x)`$ は保存等式
   ```math
   \underbrace{\dim_k\bigl(\mathfrak{g}_{\mathsf{E},x} / \mathfrak{g}_{S,x}\bigr)}_{\Delta g_S(x)\text{：減少する群軌道次元}} \;+\; \underbrace{\bigl(\dim_k H^0(\mathbb{T}_{\mathsf{E},x}) - \dim_k H^0(\mathbb{T}_{S,x})\bigr)}_{\Delta t_S(x)\text{：減少する接修復自由度}} \;+\; \underbrace{m_{\mathrm{dec}}^{\mathrm{der}}(S, x)}_{\Delta o_S(x)\text{：}\mathrm{Ext}^1\text{増加＝最小問い合わせ数}} \;=\; N_{\mathrm{froz}}(S)
   ```
   を満たす。特に $`\mathbb{R}\mathcal{M}_{\mathsf{E}} \to \mathcal{L}`$ が点 $`x`$ で滑らか（$`H^1(\mathbb{T}_{\mathsf{E},x}) = 0`$）であり、範囲凍結 $`S`$ が点 $`x = x_{\mathrm{sing}}`$ で非横断接線特異点を生じさせて見かけの接修復次元 $`\dim_k H^0(\mathbb{T}_{S, x_{\mathrm{sing}}})`$ が仮想期待値 $`\chi(\mathbb{T}_{S, x_{\mathrm{sing}}}) + \dim_k H^{-1}(\mathbb{T}_{S, x_{\mathrm{sing}}})`$ より $`+r_S > 0`$ だけ増加するとき、導来障害と最小必要問い合わせ数はともに厳密に $`+r_S`$ だけ増加する：
   ```math
   \dim_k H^1(\mathbb{T}_{S, x_{\mathrm{sing}}}) \;=\; \dim_k \mathrm{Ext}^1_k\bigl(\mathbf{L}x_{\mathrm{sing}}^*\mathbb{L}_{\mathbb{R}\mathcal{M}_S / \mathcal{L}},\, k\bigr) \;=\; m_{\mathrm{dec}}^{\mathrm{der}}(S, x_{\mathrm{sing}}) \;=\; +r_S.
   ```

**証明.**
主束商 $`q_S: \mathbb{R}X_S \to [\mathbb{R}X_S / G_S]`$ の余接推移完全三角と、制限束 $`V_S := V|_{U_S}`$ 上の導来零点 $`\mathbb{R}X_S = U_S \times^h_{V_S} U_S`$ の 2 項自由余接複体 $`[V_{S,x}^\vee \to \Omega^1_{U_S/\mathcal{L}, x}]`$ を合成して $`R`$-双対を取れば 3 項自由複体 $`\mathbb{T}_{S,x}`$ を得、$`R[\varepsilon]/(\varepsilon^2) \twoheadrightarrow R`$ 上の変形（$`J_{S,x}u = -\delta_{\ell_\varepsilon}`$ と無限小群作用 $`u \mapsto u + a_{S,x}(\xi)`$）は $`\mathrm{MC}_\bullet(\mathbb{T}_{S,x}[-1], -\delta_{\ell_\varepsilon})`$ に一致する（主張 1）。

次に部分複体包含 $`\mathbb{T}_{S,x} \hookrightarrow \mathbb{T}_{\mathsf{E},x}`$ の商複体 $`\mathbb{Q}_{S,x} = [\mathfrak{g}_{\mathsf{E},x}/\mathfrak{g}_{S,x} \xrightarrow{\bar{a}_x} T_x(U_{\mathsf{E}}/\mathcal{L})/T_x(U_S/\mathcal{L}) \to 0]`$ において、引き戻し条件 $`\mathfrak{g}_{S,x} = a_x^{-1}(T_x(U_S/\mathcal{L}))`$ により $`\bar{a}_x`$ は任意の環 $`R`$ 上で単射ゆえ $`H^{-1}(\mathbb{Q}_{S,x}) = H^1(\mathbb{Q}_{S,x}) = 0`$ となり、コホモロジー長完全列から主張 2 の 4 項完全列が直ちに従う。体 $`k`$ 上で次元交代和と定理2.5（$`n=1`$）を適用すれば保存等式が得られ、オイラー標数 $`\chi(\mathbb{T}_{S, x_{\mathrm{sing}}}) = -\dim_k H^{-1} + \dim_k H^0 - \dim_k H^1`$ と $`H^1(\mathbb{T}_{\mathsf{E}, x_{\mathrm{sing}}}) = 0`$ から $`m_{\mathrm{dec}}^{\mathrm{der}}(S, x_{\mathrm{sing}}) = \dim_k H^1(\mathbb{T}_{S, x_{\mathrm{sing}}}) = r_S`$ が従う（主張 3）。□

**例2.6a（凍結で生じる特異点での $`+r_S = +1`$ の補償増加）.**
$`\mathrm{char}(k) \neq 2`$ の体上で $`F(t; z_1, z_2) = z_1^2 + z_2 - t = 0`$（$`J_{\mathsf{E}} = (2z_1, 1)`$ は全点で階数 $`1`$、無制限系は至るところ滑らか）に対し、$`z_2 = 0`$ に凍結する範囲 $`S = \{z_1\}`$（$`N_{\mathrm{froz}}(S) = 1`$, $`\mathrm{vdim} = 0`$）を課すと $`J_S = (2z_1)`$ となる。一般横断点 $`x_{\mathrm{gen}} = (1; 1, 0)`$ では $`\dim H^0(\mathbb{T}_S) = 0, m_{\mathrm{dec}}^{\mathrm{der}} = 0`$ であるが、特異点 $`x_{\mathrm{sing}} = (0; 0, 0)`$ では $`J_S = (0)`$ へ退化して $`\dim H^0(\mathbb{T}_S) = 1`$（$`r_S = +1`$ の増加）となると同時に、$`\dim H^1(\mathbb{T}_S) = 1`$ および最小判定問い合わせ数 $`m_{\mathrm{dec}}^{\mathrm{der}}(S, x_{\mathrm{sing}}) = +1`$（$`t = \varepsilon\tau`$ の $`\tau = 0`$ 判定）が正確に $`+1`$ 増加する。

---

### 2.6 $`\mathbb{Z}`$ 上の Smith 標準形単因子による最小問い合わせ数の増加 $`+r_{\mathrm{tor}}`$ と離散 Arakelov 高さの二側評価

**設定2.7a（最小ノルム有理修復の離散 Arakelov 高さと Gram 小行列式単因子）.**
設定2.5aにおいて基礎環を $`R = \mathbb{Z}`$、点 $`x \in X_S(\mathbb{Z})`$ を固定し、$`J := J_{S,x} \in \mathbb{Z}^{m \times N}`$ が有理階数 $`r \ge 1`$ と正の特異値 $`\sigma_{\max}(J) = \sigma_1(J) \ge \cdots \ge \sigma_r(J) =: \sigma_{\min}^+(J) > 0`$ を持つとする。有理可解な整数欠陥 $`b \in \mathrm{im}_{\mathbb{Q}}(J) \cap \mathbb{Z}^m`$ の最小 Euclid ノルム有理修復 $`\hat{u} := J^+ b = \frac{1}{q_{\mathrm{den}}(\hat{u})}\tilde{u} \in \mathbb{Q}^N`$（既約共通分母 $`q_{\mathrm{den}}(\hat{u}) \in \mathbb{Z}_{\ge 1}`$）に対し、射影空間上の **離散 Arakelov 高さ**と関連する整数不変量を次で定める：
- **離散 Arakelov 高さ**：$`h_{\mathrm{Ar}}(\hat{u}) := \log q_{\mathrm{den}}(\hat{u}) + \frac{1}{2}\log\bigl(1 + \|\hat{u}\|_2^2\bigr)`$；
- **ねじれ商群における位数**：$`(\mathrm{im}_{\mathbb{Q}}(J) \cap \mathbb{Z}^m)/\mathrm{im}_{\mathbb{Z}}(J)`$ における類 $`[b]`$ の位数 $`e_S(b)`$；
- **Gram 単因子の最大公約数・最小値と消去整数**：階数 $`r`$ の行部分行列 $`J_R \in \mathbb{Z}^{r \times N}`$ の Gram 行列 $`J_R J_R^\top`$ の最大 Smith 単因子 $`d_r(J_R J_R^\top)`$ にわたる最大公約数 $`d_{\gcd}(J) := \gcd_{\mathrm{rank}(J_R)=r} d_r(J_R J_R^\top)`$、最小値 $`D_{\mathrm{Gram}}(J) := \min_{\mathrm{rank}(J_R)=r} d_r(J_R J_R^\top)`$、および付録C 補題C.4・定理C.7 の消去整数 $`g_{S,1} := \det'(J^\top J)`$。

**定理2.7（$`\mathbb{Z}`$ 上の Smith 標準形単因子による最小問い合わせ数増加と離散 Arakelov 高さの二側評価）.**
設定2.5a（$`R = \mathbb{Z}`$）および設定2.7aの下で、次が成り立つ。

1. **（Smith 標準形の非単元単因子本数による最小問い合わせ数の厳密な増加 $`+r_{\mathrm{tor}}`$）** 無制限可解欠陥の自由格子 $`E_{\mathbb{Z}} := \mathrm{im}_{\mathbb{Z}}(J_{\mathsf{E},x}) \cong \mathbb{Z}^q`$ と範囲 $`S`$ の可解部分格子 $`\Lambda_S := \mathrm{im}_{\mathbb{Z}}(J_{S,x}) \subseteq E_{\mathbb{Z}}`$ に対し、相対範囲障害群の Smith 標準形分解を
   ```math
   \mathcal{K}^1_S(x) = \frac{\mathrm{im}_{\mathbb{Z}}(J_{\mathsf{E}, x})}{\mathrm{im}_{\mathbb{Z}}(J_{S, x})} \;\cong\; \mathbb{Z}^{m_{\mathrm{dec}, \mathbb{Q}}^{\mathrm{der}}(S, x)} \;\oplus\; \bigoplus_{j=1}^{r_{\mathrm{tor}}(S, x)} \mathbb{Z} / d_j \mathbb{Z} \qquad \bigl(1 < d_1 \mid d_2 \mid \cdots \mid d_{r_{\mathrm{tor}}(S, x)}\bigr)
   ```
   とする。未知欠陥変動 $`w = \delta + \delta_0`$（$`\delta_0 \in \Lambda_S`$）が**非有界自由格子 $`E_{\mathbb{Z}} \cong \mathbb{Z}^q`$ 全体**を動き、各問い合わせとして任意の巡回アーベル群 $`C_\phi`$（$`\mathbb{Z}`$ または任意の $`\mathbb{Z}/M\mathbb{Z}`$）への群準同型 $`\phi: E_{\mathbb{Z}} \to C_\phi`$ を適応的に選択できるとき、整数一次修復可否 $`w \in \Lambda_S`$ を判定する最適な最悪時問い合わせ数は
   ```math
   m_{\mathrm{dec}, \mathbb{Z}}^{\mathrm{der}}(S, x) \;=\; m_{\mathrm{dec}, \mathbb{Q}}^{\mathrm{der}}(S, x) \;+\; r_{\mathrm{tor}}(S, x)
   ```
   に等しく、静的な単模基底問い合わせによって達成される。
2. **（最小ノルム有理修復 $`\hat{u}`$ の整除関係と離散 Arakelov 高さの二側評価）** 設定2.7aの下で、整除関係 $`e_S(b) \mid q_{\mathrm{den}}(\hat{u}) \mid d_{\gcd}(J) \mid g_{S,1}`$ および $`q_{\mathrm{den}}(\hat{u}) \mid D_{\mathrm{Gram}}(J)`$（特に $`d_{\gcd}(J) \le D_{\mathrm{Gram}}(J) \le g_{S,1}`$）ならびに厳密な二側評価
   ```math
   \log e_S(b) + \frac{1}{2}\log\!\left(1 + \frac{\|b\|_2^2}{\sigma_{\max}(J)^2}\right) \;\le\; h_{\mathrm{Ar}}(\hat{u}) \;\le\; \log D_{\mathrm{Gram}}(J) + \frac{1}{2}\log\!\left(1 + \frac{\|b\|_2^2}{\sigma_{\min}^+(J)^2}\right) \;\le\; \log g_{S,1} + \frac{1}{2}\log\!\left(1 + \frac{\|b\|_2^2}{\sigma_{\min}^+(J)^2}\right)
   ```
   が成立する。

**証明.**
**主張 1：** 最悪深さ $`k`$ の任意の適応決定木において零入力 $`w = 0 \in \Lambda_S`$ の受理経路上で評価された準同型を $`\phi_i: E_{\mathbb{Z}} \to C_i`$（$`1 \le i \le k' \le k`$）とし、核を $`K := \bigcap_{i=1}^{k'} \ker(\phi_i) \subseteq E_{\mathbb{Z}}`$ と置く。任意の $`w \in K`$ は全段階で $`\phi_i(w) = 0 = \phi_i(0)`$ を返して同じ受理葉に到達するため $`K \subseteq \Lambda_S`$ であり、全射 $`E_{\mathbb{Z}}/K \twoheadrightarrow E_{\mathbb{Z}}/\Lambda_S = \mathcal{K}^1_S(x)`$ が誘導される。一方、各 $`C_i`$ は巡回群ゆえ全射 $`\psi: \mathbb{Z}^{k'} \twoheadrightarrow \bigoplus_{i=1}^{k'} C_i`$ が存在し、PID $`\mathbb{Z}`$ 上の自由加群 $`\mathbb{Z}^{k'}`$ の部分加群 $`\psi^{-1}(\mathrm{im}\,\Phi) \cong \mathbb{Z}^r`$ は階数 $`r \le k' \le k`$ の自由加群となって全射 $`\Theta: \mathbb{Z}^r \twoheadrightarrow E_{\mathbb{Z}}/K \twoheadrightarrow \mathcal{K}^1_S(x)`$ を与える。

$`r_{\mathrm{tor}} = 0`$ なら $`-\otimes_{\mathbb{Z}}\mathbb{Q}`$ を施して $`k \ge r \ge m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}}`$ を得る。$`r_{\mathrm{tor}} \ge 1`$ なら最小単因子を割る素数 $`p \mid d_1`$ を取ると、整除列 $`d_1 \mid d_2 \mid \cdots \mid d_{r_{\mathrm{tor}}}`$ より $`p`$ は全 $`d_j`$ を割り切るため、右完全関手 $`-\otimes_{\mathbb{Z}}\mathbb{F}_p`$ を全射 $`\Theta`$ に施して全射 $`\mathbb{F}_p^r \twoheadrightarrow \mathcal{K}^1_S(x) \otimes_{\mathbb{Z}} \mathbb{F}_p \cong \mathbb{F}_p^{m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}}`$ を得、$`k \ge r \ge m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}`$ が従う。

逆に生成行列の Smith 標準形 $`U A_S V = \mathrm{diag}(1,\dots,1, d_1,\dots,d_{r_{\mathrm{tor}}}, 0,\dots,0)`$（$`U \in \mathrm{GL}_q(\mathbb{Z})`$）を取れば、$`U`$ の後半 $`r_{\mathrm{tor}} + m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}}`$ 行による剰余・線形問い合わせの静的集合が $`w \in \Lambda_S`$ を必要十分に判定する。

**主張 2：** $`q_{\mathrm{den}}(\hat{u}) b = J\tilde{u} \in \mathrm{im}_{\mathbb{Z}}(J)`$ より $`e_S(b) \mid q_{\mathrm{den}}(\hat{u})`$ である。一方、階数 $`r`$ の任意の行部分行列 $`J_R`$（対応右辺 $`b_R`$）に対し $`\hat{u} = J_R^\top (J_R J_R^\top)^{-1} b_R`$ であり、Smith 標準形から $`d_r(J_R J_R^\top) (J_R J_R^\top)^{-1} \in \mathbb{Z}^{r \times r}`$ ゆえ $`d_r(J_R J_R^\top)\hat{u} \in \mathbb{Z}^N`$、したがってすべての階数 $`r`$ 行部分行列にわたる最大公約数と最小値の双方に対して $`q_{\mathrm{den}}(\hat{u}) \mid d_{\gcd}(J)`$ および $`q_{\mathrm{den}}(\hat{u}) \mid D_{\mathrm{Gram}}(J)`$ が成り立つ。

さらに各 $`r`$ 次主小行列式 $`\det(J_R J_R^\top)`$ は $`d_r(J_R J_R^\top)`$（よって $`d_{\gcd}(J)`$）で割り切れ、Cauchy–Binet 展開 $`g_{S,1} = \det'(J^\top J) = \sum_{\lvert R\rvert = r} \det(J_R J_R^\top)`$ の各項が非負かつ $`d_{\gcd}(J)`$ の倍数であることから $`d_{\gcd}(J) \mid g_{S,1}`$ および $`d_{\gcd}(J) \le D_{\mathrm{Gram}}(J) \le \min_{\mathrm{rank}(J_R)=r}\det(J_R J_R^\top) \le g_{S,1}`$ が従う。アルキメデス項は簡約特異値分解 $`J = W\Sigma Y^\top`$（$`b = W W^\top b`$）から $`\|\hat{u}\|_2^2 = \|\Sigma^{-1} W^\top b\|_2^2 \in [\|b\|_2^2/\sigma_{\max}(J)^2,\ \|b\|_2^2/\sigma_{\min}^+(J)^2]`$ により直ちに従う。□

**例2.7a（$`2\mathbb{Z}\oplus 3\mathbb{Z}`$ 対 $`2\mathbb{Z}\oplus 6\mathbb{Z}`$ の問い合わせ数の分離と、付録C 例C.8 の精密化）.**
1. $`E_{\mathbb{Z}} = \mathbb{Z}^2`$ 内の $`\Lambda_1 = 2\mathbb{Z}\oplus 3\mathbb{Z}`$ と $`\Lambda_2 = 2\mathbb{Z}\oplus 6\mathbb{Z}`$ はともに $`m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} = 0`$ であるが、$`\Lambda_1`$ は単模行列 $`U_1 = \begin{pmatrix}-1 & 1 \\ 3 & -2\end{pmatrix}`$, $`V_1 = \begin{pmatrix}1 & 3 \\ 1 & 2\end{pmatrix}`$ により $`U_1 \mathrm{diag}(2,3) V_1 = \mathrm{diag}(1, 6)`$（$`r_{\mathrm{tor}} = 1`$）となるため単一問い合わせ $`3w_1 - 2w_2 \bmod 6`$ の **1 回**で決まるのに対し、$`\Lambda_2`$ は単因子 $`(2, 6)`$（$`r_{\mathrm{tor}} = 2`$）を持つため **2 回**の問い合わせが不可欠となる。
2. $`J = (1, 1), b = (1)`$ では $`\hat{u} = (1/2, 1/2)^\top`$, $`D_{\mathrm{Gram}}(J) = 2`$ で上界が厳密等号 $`h_{\mathrm{Ar}}(\hat{u}) = \frac{1}{2}\log 6`$ を達成し、$`J = (2), b = (1)`$ では下界も厳密等号 $`\frac{1}{2}\log 5`$ を達成する。さらに数学本文 付録C 例C.8 の向き付き三角形余微分 $`d^0(x_0,x_1,x_2) = (x_1-x_0, x_2-x_1, x_0-x_2)`$ では消去整数が $`g_1 = \eta_0 = 9`$ であったのに対し、2 行部分行列 $`J_R = \begin{pmatrix}-1 & 1 & 0 \\ 0 & -1 & 1\end{pmatrix}`$ の Gram 行列 $`J_R J_R^\top = \begin{pmatrix}2 & -1 \\ -1 & 2\end{pmatrix}`$ は Smith 単因子 $`(1, 3)`$ を持つため **$`D_{\mathrm{Gram}}(d^0) = 3 < 9 = g_1`$** となり、例C.8 で観察されていた実際の最大既約分母 $`3`$ に厳密一致する。

---

### 2.7 穿孔 $`k`$-立方体平方零塔の障害類 $`\mathfrak{o}_k`$ と $`C_2`$-ホモトピー不動点スタックの Tate ねじれ

**設定2.8a（多重平方零 $`k`$-立方体環と除算を含まない交差偏極係数）.**
任意の可換環 $`R`$ と整数 $`k \ge 2`$ に対し、$`[k] := \{1, \dots, k\}`$ 上の**多重平方零 $`k`$-立方体ジェット環**を

```math
R_k := R[\varepsilon_1, \dots, \varepsilon_k] / (\varepsilon_1^2, \dots, \varepsilon_k^2) = \bigoplus_{J \subseteq [k]} R \cdot \varepsilon_J \qquad \Bigl(\varepsilon_J := \prod_{i \in J} \varepsilon_i,\ \varepsilon_\varnothing := 1\Bigr)
```

とし、次数切断環 $`R_k^{(\le d)} := R_k / (\bigoplus_{\lvert J\rvert > d} R\varepsilon_J)`$、特に**穿孔 $`k`$-立方体環**を $`R_k^\partial := R_k^{(\le k-1)} = R_k / (\varepsilon_1 \cdots \varepsilon_k)`$、最高次単項核を $`I_{\mathrm{top}}^{(k)} := R \cdot \varepsilon_{[k]}`$ と置く。また多項式 $`f \in R[x_\alpha]`$、基準点 $`c_0 \in B_0^\Lambda`$、および $`r \ge 2`$ 個のベクトル $`u_1, \dots, u_r \in B_0^\Lambda`$ に対し、形式展開 $`f(c_0 + \sum_{j=1}^r t_j u_j) \in B_0[t_1, \dots, t_r]`$ における無平方単項式 $`t_1 t_2 \cdots t_r`$ の係数を**除算を含まない $`r`$ 重交差偏極係数** $`\Delta_{f, c_0}^{(r)}(u_1, \dots, u_r) \in B_0`$ と定め、$`[k]`$ の $`2`$ ブロック以上の非順序集合分割の全体を $`\Pi_{\ge 2}([k])`$ と書く。

**定理2.8（穿孔 $`k`$-立方体平方零塔における除算を含まない障害類 $`\mathfrak{o}_k`$ と $`C_2`$-ホモトピー不動点 Tate ねじれ）.**
任意の可換環 $`R`$ 上で次が成り立つ。

1. **（$`k \ge 4`$ の非平方零性と次数別平方零塔）** 非零環 $`R \neq 0`$ 上で高次イデアル $`I_{\ge 2} := \bigoplus_{\lvert J\rvert \ge 2} R\varepsilon_J \subset R_k`$ は、すべての $`k \ge 4`$ で $`\varepsilon_{\{1,2\}} \cdot \varepsilon_{\{3,4\}} = \varepsilon_{\{1,2,3,4\}} \neq 0`$ となるため**平方零ではない**。一方、添加イデアル $`\mathfrak{m}_{R_k} := (\varepsilon_1, \dots, \varepsilon_k) \subset R_k`$ に対し、次数別塔の各段 $`R_k^{(\le d)} \twoheadrightarrow R_k^{(\le d-1)}`$（特に最終段 $`0 \to I_{\mathrm{top}}^{(k)} \to R_k \to R_k^\partial \to 0`$）は $`\mathfrak{m}_{R_k} \cdot I_{\mathrm{top}}^{(k)} = 0`$ を満たす平方零拡大であり、穿孔立方体面の半順序集合 $`\{I \subseteq [k] \mid I \neq \varnothing\}`$ 上の逆極限同型 $`R_k^\partial \xrightarrow{\sim} \varprojlim_{\varnothing \neq I \subseteq [k]} R_k / (\varepsilon_i : i \in I)`$ により $`k`$ 個の $`(k-1)`$-部分立方体面環の整合族と同一視される。
2. **（除算を含まない非順序分割偏極公式と標準余接障害類 $`\mathfrak{o}_k`$）** 可換 $`R`$-代数 $`A`$、基準射 $`a_0: A \to B_0`$、および穿孔 $`k`$-立方体持ち上げ $`a_{\le k-1}: A \to B_0 \otimes_R R_k^\partial`$ に対し、Quillen–Illusie 余接複体の標準障害類
   ```math
   \mathfrak{o}_k(a_{\le k-1}) \;\in\; \mathrm{Ext}^1_A\bigl(\mathbb{L}_{A/R},\; B_0 \otimes_R I_{\mathrm{top}}^{(k)}\bigr)
   ```
   が表示独立に定まり、完全な $`k`$-立方体持ち上げ $`\tilde{a}: A \to B_0 \otimes_R R_k`$ の存在と $`\mathfrak{o}_k(a_{\le k-1}) = 0`$ とは同値である。多項式表示 $`A = P / I`$ 上で $`a_{\le k-1}(\bar{x}_\alpha) = c_{0,\alpha} + \sum_{\varnothing \neq J \subsetneq [k]} w_J(\alpha)\varepsilon_J`$ と書くとき、$`\mathfrak{o}_k(a_{\le k-1})`$ を代表する $`A`$-線形準同型 $`r_w: I / I^2 \to B_0 \otimes_R I_{\mathrm{top}}^{(k)}`$ は一切の除算を含まない公式
   ```math
   r_w(\bar{f}) \;=\; \left(\sum_{\pi = \{B_1, \dots, B_r\} \in \Pi_{\ge 2}([k])} \Delta_{f, c_0}^{(r)}\bigl(w_{B_1}, \dots, w_{B_r}\bigr)\right) \otimes \varepsilon_1 \cdots \varepsilon_k \qquad (f \in I)
   ```
   で厳密に与えられる。
3. **（$`C_2`$-ホモトピー不動点スタック $`\mathbb{R}\mathcal{M}^{hC_2}`$ の Tate ねじれと連結成分間の跳躍）** 対合 $`C_2 = \{1, \sigma\}`$ が作用する導来スタック射のホモトピー不動点スタック $`\mathbb{R}\mathcal{M}^{hC_2} := \varprojlim_{BC_2}^h \mathbb{R}\mathcal{M} \to \mathcal{L}^{hC_2}`$ の自己双対点 $`\tilde{x}`$ における接複体は $`(\mathbb{T}_x)^{hC_2} = \mathbf{R}\Gamma(C_2, \mathbb{T}_x)`$ で与えられる。座標反転対合 $`(\sigma \cdot z)_t = z_{L-1-t}`$ を持つ整数格子 $`M_L = \mathbb{Z}^L`$ 上では、偶数長 $`L = 2m`$ で $`\widehat{H}^*(C_2, \mathbb{Z}^{2m}) = 0`$ となるのに対し、**奇数長 $`L = 2m+1`$ では中点不動直和因子から非零の 2-周期 Tate コホモロジーねじれ**
   ```math
   \widehat{H}^{2q}\bigl(C_2,\, \mathbb{Z}^{2m+1}\bigr) = \frac{(M_{2m+1})^{C_2}}{N_{C_2}(M_{2m+1})} \;\cong\; \mathbb{Z} / 2\mathbb{Z} \qquad (\forall q \in \mathbb{Z})
   ```
   が現れ、自己双対和方程式 $`z + \sigma(z) = c`$（$`c \in (\mathbb{Z}^{2m+1})^{C_2}`$）の整数可解性は中点偶奇類 $`[c_m \bmod 2] = 0 \in \widehat{H}^0(C_2, \mathbb{Z}^{2m+1})`$ と同値になる。また $`\mathrm{char}(k) \neq 2`$ の体上で中点対合条件 $`(2x_m)^2 = 4\beta^2`$（$`\beta \in k^\times`$）は $`X(k)`$ を直交冪等元で $`\mathcal{C}_+ \sqcup \mathcal{C}_-`$（$`x_m = \pm\beta`$）へ分離し、一方の成分と交わらない固定値変更は中点不動点反転を伴う成分間距離 $`\mathrm{dist}_H(\mathcal{C}_+, \mathcal{C}_-)`$ への不連続な修復費用の増加を強制する。

**証明.**
**主張 1：** 単項式の次数加算 $`\lvert I \cup J\rvert = \lvert I\rvert + d \ge d + 1 > d`$ および $`\bigcap_{i=1}^k (\varepsilon_i) = R\varepsilon_{[k]}`$ から直ちに従う。

**主張 2：** $`\mathfrak{m}_{R_k} \cdot I_{\mathrm{top}}^{(k)} = 0`$ により $`B_0 \otimes_R I_{\mathrm{top}}^{(k)}`$ 上の $`A`$-作用が $`a_0`$ を経由するため Quillen–Illusie 変形論が適用できる。非空真部分集合 $`J \subsetneq [k]`$ ごとに独立平方零変数 $`t_J^2 = 0`$ を持つ補助環 $`S_k = B_0[t_J]/(t_J^2)`$ から $`B_0 \otimes_R R_k`$ への準同型 $`\Psi(t_J) := 1 \otimes \varepsilon_J`$（$`\varepsilon_J^2 = 0`$ より環準同型として well-defined）を取ると、$`S_k`$ 内で $`f(c_0 + \sum_J t_J w_J)`$ は無平方単項式 $`t_{B_1}\cdots t_{B_r}`$ と係数 $`\Delta_{f, c_0}^{(r)}(w_{B_1}, \dots, w_{B_r})`$ に除算なしで展開され、$`\Psi(t_{B_1}\cdots t_{B_r})`$ が $`1 \otimes \varepsilon_{[k]}`$ となる条件はまさに $`\{B_1, \dots, B_r\} \in \Pi_{\ge 2}([k])`$（$`r \ge 2`$ 個の互いに素な非空ブロックによる $`[k]`$ の分割）に一致する。

**主張 3：** ホモトピー極限 $`\varprojlim_{BC_2}^h`$ と無限小持ち上げの可換性、および $`\mathbb{Z}[C_2]`$-加群の直和分解 $`M_{2m} \cong \mathbb{Z}[C_2]^{\oplus m}`$（誘導加群ゆえ Tate コホモロジー消滅）対 $`M_{2m+1} \cong \mathbb{Z}[C_2]^{\oplus m} \oplus \mathbb{Z}_{\mathrm{triv}}`$（$`\mathbb{Z}_{\mathrm{triv}}`$ 上 $`1-\sigma = 0,\ N_{C_2} = 2`$）、ならびに直交冪等元 $`e_\pm = \frac{1}{2}(1 \pm \beta^{-1}x_m)`$ による開閉分離から従う。□

**例2.8a（標数 $`2`$ の 4 次干渉 $`p_1 p_2 p_3 p_4 = 0`$ と、$`\mathbb{F}_7^5`$ 自己双対多様体の全 6 解・距離 5 の成分間移動）.**
1. **標数 $`2`$ の穿孔 4-立方体障害**：$`R = \mathbb{F}_2`$, $`A = \mathbb{F}_2[p_1, p_2, p_3, p_4]/(p_1 p_2 p_3 p_4)`$, 基点 $`a_0 = 0`$, 一次方向 $`v_i = e_i`$ に対し、$`a_{\le 3}(p_i) = \varepsilon_i \in R_4^\partial`$ は 3 本以下の全部分合成で無矛盾（次数 $`\le 3`$ 打ち切り検査では障害 $`0`$）であるが、$`\Pi_{\ge 2}([4])`$（全 14 分割）のうち 4 ブロック分割 $`\{\{1\},\{2\},\{3\},\{4\}\}`$ のみが $`\Delta_{f, 0}^{(4)}(e_1,e_2,e_3,e_4) = 1 \in \mathbb{F}_2`$ を与え（残り 13 分割は下位補正項 $`w_J`$ の選び方によらず $`0`$）、除算なしで $`\mathfrak{o}_4(a_{\le 3}) = [\varepsilon_{1234}] \neq 0`$ を検出する。
2. **$`\mathbb{F}_7^5`$ 上の自己双対巡回多様体の全 6 解と成分間移動**：$`k = \mathbb{F}_7`$, 奇数周期 $`L = 5`$（添字 $`t \in \mathbb{Z}/5\mathbb{Z}`$）上で、対合条件 $`(x_t + x_{4-t})^2 = 4`$ と隣接階差条件 $`(x_t - x_{t-1} - 4)^2 = 4`$（階差 $`\delta_t \in \{-1, +2\}`$, 閉路和 $`\sum_{t=0}^4 \delta_t = 0 \implies +2`$ が 4 個・$`-1`$ が 1 個）の連立系を解くと、$`\mathbb{F}_7^5`$（全 $`16{,}807`$ 点）内の解は中点 $`x_2 \in \{1, 6\}`$ で分裂する次の **6 個**に尽きる：
   ```math
   \mathcal{C}_+\ (x_2 = 1):\;\; \bigl\{(0, 2, 1, 3, 5),\; (0, 6, 1, 3, 5),\; (4, 6, 1, 3, 5)\bigr\}, \qquad \mathcal{C}_-\ (x_2 = 6):\;\; \bigl\{(2, 4, 6, 1, 0),\; (2, 4, 6, 1, 3),\; (2, 4, 6, 5, 0)\bigr\}.
   ```
   $`\mathcal{C}_+`$ 内部は隣接 Hamming 距離 $`1`$ の鎖で結ばれている一方、$`\mathcal{C}_+`$ と $`\mathcal{C}_-`$ の各座標値集合は第 0〜4 座標すべてで互いに素（$`\{0,4\}\cap\{2\} = \{2,6\}\cap\{4\} = \{1\}\cap\{6\} = \{3\}\cap\{1,5\} = \{5\}\cap\{0,3\} = \varnothing`$）であり、全対 $`(x, y) \in \mathcal{C}_+ \times \mathcal{C}_-`$ で $`\mathrm{dist}_H(x, y) = 5 = L`$ となる。ゆえに初期解 $`(0, 2, 1, 3, 5) \in \mathcal{C}_+`$ で始端を $`x_0: 0 \mapsto 2`$ へ固定変更した瞬間、$`\mathcal{C}_+ \to \mathcal{C}_-`$ への成分間移動が強制され、残り全 $`L - 1 = 4`$ 座標の一斉書換えが不可避となる。

---

## 3. Daedalus（ダイダロス：印付き二重圏の $`(\infty,2)`$-Lax 進化と導来ブローアップによる表示変換）

単一の固定仕様のもとで範囲相対修復の全体を分類する Ariadne-$`\infty`$ に対し、本節では変化する仕様の小圏 $`\mathcal{L}`$ に沿う離散進化と表示変換を扱う **Daedalus（ダイダロス）** を構築する。前半（3.1〜3.4節）では、段階最小費用進化がなぜ経路依存ドリフト・撤去後のヒステリシス・0 次 Fitting 退化軌跡への到達を生むのかを印付き二重圏の $`(\infty,2)`$-Lax 関手として特徴づける。後半（3.5〜3.7節）では、外部公開セパレータ上の正則関数関係を導来順像同値で無損失に保ったまま不能証拠の支持ハイパーグラフの最小横断数を減少させる $`\mathbb{Z}`$ 上の双有理解消と、余接複体の推移完全三角による上界不等式を確立する。

### 3.1 groupoid ファイバー局所共デカルト・ファイブレーションにおける離散 $`\mathbb{Z}`$-ファイバー曲率の消滅

**設定3.0（仕様の小圏と段階最小費用輸送）.**
$`\mathcal{L}`$ を仕様表示の小圏とし、各対象 $`\ell \in \mathrm{Ob}(\mathcal{L})`$ に実現 1-groupoid $`\mathcal{M}_\ell`$（対象集合 $`X_\ell := \mathrm{Ob}(\mathcal{M}_\ell)`$、射は同型再同定すなわち 1-ゲージ同値）を与える。各射 $`f: \ell_0 \to \ell_1`$ に 1-ゲージ不変な段階遷移費用 $`c_f: X_{\ell_0} \times X_{\ell_1} \to \mathbb{R}_{\ge 0}`$（$`c_{\mathrm{id}_\ell}(x, x') = 0 \iff x \simeq_{\mathrm{gauge}} x'`$）を与え、最小費用持ち上げ $`f_!(x_0) \in \operatorname*{argmin}_{x_1 \in X_{\ell_1}} c_f(x_0, x_1)`$ が同変関手 $`f_!: \mathcal{M}_{\ell_0} \to \mathcal{M}_{\ell_1}`$（$`(\mathrm{id}_\ell)_! = \mathrm{id}_{\mathcal{M}_\ell}`$）を定めるとする。

**命題3.1（groupoid ファイバー局所共デカルト・ファイブレーションにおける離散曲率の恒等消滅）.**
関手 $`p: \mathcal{E} \to \mathcal{L}`$ を各ファイバー $`\mathcal{E}_\ell = \mathcal{M}_\ell`$ が 1-groupoid（すべての垂直射が可逆な同型射）である局所共デカルト・ファイブレーション（Lurie *HTT* §2.4.2；1-圏における第11章・2.3節の opcartesian 持ち上げの局所版）とし、各 $`f: \ell_0 \to \ell_1`$ と $`x_0 \in \mathcal{M}_{\ell_0}`$ に局所 $`p`$-共デカルト射 $`\widetilde{f}_{x_0}: x_0 \to f_!(x_0)`$ を選ぶ。このとき：
1. 任意の 2-単体 $`\ell_0 \xrightarrow{f} \ell_1 \xrightarrow{g} \ell_2`$ と $`x_0 \in \mathcal{M}_{\ell_0}`$ に対し、$`g_!(f_!(x_0))`$ と $`(g \circ f)_!(x_0)`$ は常に同一の同型類に属し、$`\ell \mapsto \pi_0(\mathcal{M}_\ell)`$ は厳密関手 $`\mathcal{L} \to \mathbf{Set}`$ となる。
2. とりわけ各ファイバーが自明な自己同型群を持つ離散格子点集合 $`\mathcal{M}_\ell = \mathrm{disc}(X_\ell(\mathbb{Z}))`$（$`X_\ell(\mathbb{Z}) \subseteq \mathbb{Z}^N`$）であるとき、すべての 2-単体上で厳密等式
   ```math
   g_!\bigl(f_!(x_0)\bigr) \;=\; (g \circ f)_!(x_0)
   ```
   が強制されて $`p`$ は厳密な共デカルト・ファイブレーションへ退化し、任意の可換正方形 $`\square`$ に沿う経路差および任意のレトラクション $`r \circ f = \mathrm{id}_{\ell_0}`$ に沿う残留差は恒等的に $`0`$ となる。したがって $`g_!(f_!(x_0)) \neq (g \circ f)_!(x_0)`$ を起こす離散最小費用輸送は、いかなる groupoid ファイバー局所共デカルト・ファイブレーションによっても表現できない。

**証明.**
2-単体 $`(f, g)`$ において、$`g \circ f`$ 上の局所 $`p`$-共デカルト射 $`\widetilde{g \circ f}_{x_0}: x_0 \to (g \circ f)_!(x_0)`$ の普遍性を同じ基底射 $`g \circ f`$ 上の合成射 $`\widetilde{g}_{f_!(x_0)} \circ \widetilde{f}_{x_0}: x_0 \to g_!(f_!(x_0))`$ に適用すると、ファイバー $`\mathcal{M}_{\ell_2}`$ 内の垂直射 $`\alpha_{f,g}(x_0): (g \circ f)_!(x_0) \to g_!(f_!(x_0))`$ が一意に誘導される。$`\mathcal{M}_{\ell_2}`$ が groupoid ゆえ $`\alpha_{f,g}(x_0)`$ は同型射であり $`[(g \circ f)_!(x_0)] = [g_!(f_!(x_0))] \in \pi_0(\mathcal{M}_{\ell_2})`$ が従う（主張 1）。さらに $`\mathcal{M}_{\ell_2} = \mathrm{disc}(X_{\ell_2}(\mathbb{Z}))`$ では相異なる対象間の $`\mathrm{Hom}`$ 集合が空であるため、$`\alpha_{f,g}(x_0)`$ の存在から $`(g \circ f)_!(x_0) = g_!(f_!(x_0))`$ が一意に強制され、可換正方形 $`g_B \circ f_A = g_A \circ f_B`$ でもレトラクション $`r \circ f = \mathrm{id}_{\ell_0}`$ でも差は恒等的に $`0`$ となる（主張 2）。□

**反例3.1a（離散 $`\mathbb{Z}`$-ファイバー上の非零レトラクション・ドリフト）.**
$`r \circ f = \mathrm{id}_{\ell_0}`$ を満たす 2 対象圏上で、自明な自己同型群を持つ離散ファイバー $`X_{\ell_0}(\mathbb{Z}) = \{(u, z) \in \mathbb{Z}^2 \mid u + z = 0\}`$, $`X_{\ell_1}(\mathbb{Z}) = \{(u, z) \in \mathbb{Z}^2 \mid 2u + z = 10\}`$ と二次費用 $`\Delta u^2 + \Delta z^2`$ を取ると、$`f_!(0, 0) = (4, 2)`$（$`5(u-4)^2 + 20`$ の一意最小点）、$`r_!(4, 2) = (1, -1)`$（$`2(u-1)^2 + 18`$ の一意最小点）となり、$`r_!(f_!(0, 0)) = (1, -1) \neq (0, 0) = (r \circ f)_!(0, 0)`$ が生じる。

---

### 3.2 印付き二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ の $`(\infty,2)`$-Lax 構成・3-単体離散 Bianchi 恒等式・観測同値印クラス

**定義3.2a（印付き進化二重圏 $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ と操作語に関する観測同値関係 $`R_{\mathrm{obs}}`$）.**
設定3.0のデータに加え、各 $`X_\ell`$ が 1-ゲージ作用と両立する周囲変位アーベル群 $`V_\ell`$ 上のアフィン torsor に埋め込まれているとする。
1. **自由経路圏からの降下と印付き垂直圏**：$`\mathcal{L}`$ の基礎グラフが生成する自由経路圏 $`F(\mathcal{L}_1) \twoheadrightarrow \mathcal{L}`$ 上では経路連接輸送は厳密な共デカルト・ファイブレーションをなす。各 $`\ell \in \mathrm{Ob}(\mathcal{L})`$ 上の**印付き垂直変位圏** $`(\mathcal{V}_\ell, W_\ell^{\mathrm{gauge}})`$ を次で構成する：
   - 対象集合は $`X_\ell`$、**印付き可逆垂直射**は $`W_\ell^{\mathrm{gauge}} := \mathrm{Mor}(\mathcal{M}_\ell)`$（1-ゲージ同値）とする；
   - **非可逆垂直変位射** $`\delta: y \rightsquigarrow y'`$ は、単体的圏化 $`\mathfrak{C}[N(\mathcal{L})]`$ の経路縮約 $`(g, f) \Rightarrow g \circ f`$ に沿う終点比較射 $`g_!(f_!(x_0)) \rightsquigarrow (g \circ f)_!(x_0)`$、順像関手 $`h_!(\delta): h_!(y) \rightsquigarrow h_!(y')`$、および許容状態遷移モノイド作用から生成され、$`\mathfrak{C}[N(\mathcal{L})]`$ の立方体コヒーレンス関係・垂直射 $`\delta: x_0 \rightsquigarrow x'_0`$ に対する自然性関係 $`(g \circ f)_!(\delta) \bullet \sigma_{f,g}(x_0) = \sigma_{f,g}(x'_0) \bullet g_!(f_!(\delta))`$・および $`h_!`$ に関する合同閉包（いずれも始点と終点が一致するため変位評価 $`\mathrm{disp}_\ell(y \rightsquigarrow y') = y' - y \in V_\ell`$ と整合する）で割った射とする。
   対象 $`(\ell, x)`$、水平射 $`\widetilde{f}_{x_0}: (\ell_0, x_0) \to (\ell_1, f_!(x_0))`$、垂直射 $`\mathcal{V}_\ell`$、および各 2-単体 $`\ell_0 \xrightarrow{f} \ell_1 \xrightarrow{g} \ell_2`$ 上の **垂直 Lax 障害 2-セル**
   ```math
   \sigma_{f,g}(x_0): \; g_!\bigl(f_!(x_0)\bigr) \;\Longrightarrow\; (g \circ f)_!(x_0) \qquad \text{in }\mathcal{V}_{\ell_2}
   ```
   （正規化条件 $`\sigma_{\mathrm{id}, g} = \mathrm{id},\ \sigma_{f, \mathrm{id}} = \mathrm{id}`$）がなす構造を **印付き進化二重圏** $`\mathbb{D}(\mathcal{M}/\mathcal{L})`$ と定義する。
2. **操作語に関する観測同値関係 $`R_{\mathrm{obs}}`$（第9章 9.1節）と観測同値印クラス $`W_{\ell_0}^{\mathrm{obs}}`$**：仕様 $`\ell_0`$ 上の許容操作モノイド $`\Sigma_{\mathrm{old}}^*`$ の 1-ゲージ同変な右作用 $`(x, w) \mapsto \tau_w(x)`$（$`x \simeq_{\mathrm{gauge}} x' \implies \tau_w(x) \simeq_{\mathrm{gauge}} \tau_w(x')`$）と 1-ゲージ不変な外部保護観測写像 $`\mathrm{obs}_0: X_{\ell_0} \to O_{\ell_0}`$（$`x \simeq_{\mathrm{gauge}} x' \implies \mathrm{obs}_0(x) = \mathrm{obs}_0(x')`$）に対し、**操作語に関する観測同値関係** $`R_{\mathrm{obs}} \subseteq X_{\ell_0} \times X_{\ell_0}`$ を
   ```math
   (x, x') \in R_{\mathrm{obs}} \;\Longleftrightarrow\; \forall w \in \Sigma_{\mathrm{old}}^*,\quad \mathrm{obs}_0\bigl(\tau_w(x)\bigr) = \mathrm{obs}_0\bigl(\tau_w(x')\bigr)
   ```
   で定める。有向射全体を Gabriel–Zisman 圏局所化すると 2-out-of-6 飽和によって $`R_{\mathrm{obs}}`$ 外の射まで可逆化し得るため、圏局所化は取らず、始点と終点が $`R_{\mathrm{obs}}`$ 同値な垂直射からなる**観測同値印クラス** $`W_{\ell_0}^{\mathrm{obs}} := \{\delta \in \mathrm{Mor}(\mathcal{V}_{\ell_0}) \mid (s(\delta), t(\delta)) \in R_{\mathrm{obs}}\} \supseteq W_{\ell_0}^{\mathrm{gauge}}`$（および観測同値商集合 $`X_{\ell_0} / R_{\mathrm{obs}}`$）を定める。

**定理3.2（正規化 Lax 2-関手性・3-単体離散 Bianchi 恒等式・最小補助記憶容量 $`B_{\min}`$）.**
定義3.2aの下で次が成り立つ。

1. **（正規化 Lax 2-関手性と 3-単体離散 Bianchi コサイクル恒等式）** 割り当て $`\ell \mapsto (\mathcal{V}_\ell, W_\ell^{\mathrm{gauge}})`$, $`f \mapsto f_!`$, $`(f, g) \mapsto \sigma_{f,g}`$ は正規化 Lax 2-関手 $`\mathcal{L} \to \mathbf{Cat}_{\mathrm{mk}}`$ を定め、任意の 3-単体 $`\ell_0 \xrightarrow{f} \ell_1 \xrightarrow{g} \ell_2 \xrightarrow{h} \ell_3`$ と $`x_0 \in X_{\ell_0}`$ に対してファイバー $`\mathcal{V}_{\ell_3}`$ 内の垂直合成 $`\bullet`$ に関する **3-単体結合コサイクル（離散 Bianchi）恒等式**
   ```math
   \sigma_{g \circ f, h}(x_0) \bullet h_!\bigl(\sigma_{f,g}(x_0)\bigr) \;=\; \sigma_{f, h \circ g}(x_0) \bullet \sigma_{g, h}\bigl(f_!(x_0)\bigr)
   ```
   が厳密に成立する。
2. **（単一 Lax 障害 $`\sigma_{f,g}`$ の 3 つの特殊化と最小補助記憶容量 $`B_{\min}`$）**
   - **(i) 離散経路順序曲率**：可換正方形 $`\square_{A,B}`$（$`d_{AB} := g_B \circ f_A = g_A \circ f_B: \ell_0 \to \ell_{AB}`$）上の余スパン $`x_{A \to B} \xRightarrow{\sigma_{f_A, g_B}} d_{AB,!}(x_0) \xLeftarrow{\sigma_{f_B, g_A}} x_{B \to A}`$ は変位群 $`V_{\ell_{AB}}`$ において対角項を相殺し、**離散経路順序曲率** $`\mathcal{F}_\nabla(\square_{A,B})(x_0) := x_{A \to B} - x_{B \to A} = \mathrm{disp}(\sigma_{f_B, g_A}(x_0)) - \mathrm{disp}(\sigma_{f_A, g_B}(x_0))`$ を定める。
   - **(ii) 撤去後ヒステリシス**：レトラクション $`r \circ f = \mathrm{id}_{\ell_0}`$ 上の 2-セル $`\mathcal{H}_{f,r}(x_0) := \sigma_{f,r}(x_0): r_!(f_!(x_0)) \Rightarrow x_0`$ が $`W_{\ell_0}^{\mathrm{gauge}}`$ に属することが、1-ゲージ同値までの無残留復帰の必要十分条件を与える。
   - **(iii) 往復冪等公理を仮定しないレトラクション可逆性と情報下界**：$`R_{\mathrm{obs}}`$ は 1-ゲージ同値を含み $`\Sigma_{\mathrm{old}}^*`$-作用で閉じた合同同値関係をなし、前進写像 $`\mathrm{fwd} := m_!: X_{\ell_0} \to Y`$ とレトラクション射 $`r`$（$`r \circ m = \mathrm{id}_{\ell_0}`$）が復帰後の全後続語 $`w \in \Sigma_{\mathrm{old}}^*`$ 下で外部観測を保つ必要十分条件は、ヒステリシス 2-セル $`\mathcal{H}_{m,r}(x_0)`$ が全 $`x_0 \in X_{\ell_0}`$ で観測同値印クラス $`W_{\ell_0}^{\mathrm{obs}}`$ に属する（すなわち $`[r_!(m_!(x_0))] = [x_0] \in X_{\ell_0} / R_{\mathrm{obs}}`$ となる）ことである。補助記憶集合 $`\mathcal{C}_{\mathrm{mem}}`$ を伴う拡張対 $`(\widetilde{\mathrm{fwd}}(x) = (\mathrm{fwd}(x), \lambda(x)),\ \widetilde{r}_!)`$ が全 $`x \in X_{\ell_0}`$ で観測無損失の復帰 $`(\widetilde{r}_!(\widetilde{\mathrm{fwd}}(x)), x) \in R_{\mathrm{obs}}`$ を達成するための最小最悪ビット容量は厳密に
     ```math
     B_{\min} \;=\; \sup_{y \in \mathrm{im}(\mathrm{fwd})} \log_2 \bigl|\mathrm{fwd}^{-1}(y) / R_{\mathrm{obs}}\bigr|
     ```
     で与えられる（任意の有効な補助記憶は $`\log_2 \lvert\mathcal{C}_{\mathrm{mem}}\rvert \ge B_{\min}`$ を満たし、$`B_{\min} < \infty`$ なら $`\lceil B_{\min} \rceil`$ ビットで達成可能）。

**証明.**
**(1)** 単体的圏化 $`\mathfrak{C}[\Delta^3]`$ の射空間 $`\mathrm{Map}_{\mathfrak{C}[\Delta^3]}(0, 3) = (\Delta^1)^2`$ の 4 頂点は $`y_{00} = h_!(g_!(f_!(x_0)))`$, $`y_{10} = h_!((g \circ f)_!(x_0))`$, $`y_{01} = (h \circ g)_!(f_!(x_0))`$, $`y_{11} = (h \circ g \circ f)_!(x_0)`$ を与え、上右 2 辺の合成 $`\sigma_{g \circ f, h}(x_0) \bullet h_!(\sigma_{f,g}(x_0))`$ と左下 2 辺の合成 $`\sigma_{f, h \circ g}(x_0) \bullet \sigma_{g, h}(f_!(x_0))`$ は定義3.2a(1) の立方体コヒーレンス関係により $`\mathcal{V}_{\ell_3}`$ 内で等しく、変位評価でも $`h_!`$ の線形性を一切仮定せず望遠鏡和 $`(y_{11} - y_{10}) + (y_{10} - y_{00}) = y_{11} - y_{00} = (y_{11} - y_{01}) + (y_{01} - y_{00})`$ により厳密一致する。

**(2)** (i), (ii) は $`d_{AB,!}(x_0)`$ の相殺と $`(\mathrm{id}_{\ell_0})_!(x_0) = x_0`$ から直ちに従う。(iii) では 1-ゲージ同変性・不変性と $`\tau_w(\tau_u(x)) = \tau_{uw}(x)`$ から $`R_{\mathrm{obs}}`$ が 1-ゲージ同値を含み右作用で閉じた同値関係をなすことが従い、$`\mathcal{H}_{m,r}(x_0) = \sigma_{m,r}(x_0): r_!(m_!(x_0)) \Rightarrow (r \circ m)_!(x_0) = x_0`$ の始点・終点を定義3.2a(2) に代入すれば $`\mathcal{H}_{m,r}(x_0) \in W_{\ell_0}^{\mathrm{obs}} \iff (r_!(m_!(x_0)), x_0) \in R_{\mathrm{obs}} \iff \forall w \in \Sigma_{\mathrm{old}}^*,\ \mathrm{obs}_0(\tau_w(r_!(m_!(x_0)))) = \mathrm{obs}_0(\tau_w(x_0))`$ が全 $`x_0 \in X_{\ell_0}`$ で直接成立する。

また固定した $`y \in \mathrm{im}(\mathrm{fwd})`$ のファイバー内の 2 元 $`x, x' \in \mathrm{fwd}^{-1}(y)`$ が $`\lambda(x) = \lambda(x')`$ を満たせば $`\hat{x} := \widetilde{r}_!(y, \lambda(x)) = \widetilde{r}_!(y, \lambda(x'))`$ を介して $`(x, \hat{x}), (\hat{x}, x') \in R_{\mathrm{obs}}`$ ゆえ推移律から $`(x, x') \in R_{\mathrm{obs}}`$ となる。よって $`\lambda|_{\mathrm{fwd}^{-1}(y)}`$ は単射 $`(\mathrm{fwd}^{-1}(y)/R_{\mathrm{obs}}) \hookrightarrow \mathcal{C}_{\mathrm{mem}}`$ を誘導し $`\log_2 \lvert\mathcal{C}_{\mathrm{mem}}\rvert \ge B_{\min}`$ を強制する。逆に $`\lvert\mathcal{C}_{\mathrm{mem}}\rvert \ge 2^{\lceil B_{\min} \rceil}`$ あれば各 $`y`$ ごとに商集合からの単射符号化と代表元選択切断を組むことで全 $`x`$ 上の無損失復帰が構成される。□

**例3.2b（3-単体離散 Bianchi 恒等式の有理検算）.**
$`X_{(t_1, t_2)}(\mathbb{Q}) = \{(u, z) \in \mathbb{Q}^2 \mid (1+t_1)u + z = t_2\}`$（費用 $`\Delta u^2 + \Delta z^2`$）上の 3-単体 $`(0,0) \xrightarrow{f} (0,10) \xrightarrow{g} (1,10) \xrightarrow{h} (0,0)`$ と $`x_0 = (0,0)`$ を取ると、$`f_!(0,0) = (5,5)`$, $`g_!(5,5) = (3,4)`$, $`(g \circ f)_!(0,0) = (4,2)`$, および $`h_!(u,z) = (\frac{u-z}{2}, -\frac{u-z}{2})`$ より、終点ファイバーの 4 頂点は $`y_{00} = (-\frac{1}{2}, \frac{1}{2})`$, $`y_{10} = (1, -1)`$, $`y_{01} = (0, 0)`$, $`y_{11} = (0, 0)`$ となる。このとき左辺 $`\mathrm{disp}(\sigma_{g \circ f, h}) + \mathrm{disp}(h_!\sigma_{f,g}) = (-1, 1) + (\frac{3}{2}, -\frac{3}{2}) = (\frac{1}{2}, -\frac{1}{2})`$ と右辺 $`\mathrm{disp}(\sigma_{f, h \circ g}) + \mathrm{disp}(\sigma_{g,h}(f_!x_0)) = (0, 0) + (\frac{1}{2}, -\frac{1}{2}) = (\frac{1}{2}, -\frac{1}{2})`$ が厳密に一致する。

---

### 3.3 双線形 Law 上の離散有理曲率の閉形式・撤去後の Fitting 退化・O'Neill 微分曲率極限

**定理3.3（双線形 Law 族の離散有理曲率閉形式・整数ドリフト・0 次 Fitting 退化・O'Neill 極限一致）.**
仕様空間 $`\ell = (t_1, t_2) \in \mathbb{Q}^2`$ 上の実現ファイバー $`X_{(t_1, t_2)}(R) := \{(u, z)^\top \in R^2 \mid (1 + t_1)u + z - t_2 = 0\}`$（$`R \in \{\mathbb{Q}, \mathbb{Z}\}`$, 費用 $`\Delta u^2 + \Delta z^2`$, 初期点 $`\ell_0 = (0,0),\ x_0 = (0,0)^\top`$）において次が成り立つ。

1. **（任意の有限ステップ幅に対する厳密有理閉形式）** 任意の $`(a, b) \in \mathbb{Q}^2`$ に対し、$`(0,0)`$ から $`\ell_A = (a,0)`$ および $`\ell_B = (0,b)`$ を経て $`\ell_{AB} = (a,b)`$ へ至る正方形 $`\square_{a,b}`$ の $`\mathbb{Q}`$ 上の段階最小費用終点と離散経路順序曲率は
   ```math
   x_{A \to B} = \frac{b}{1 + (1 + a)^2}\begin{pmatrix} 1 + a \\ 1 \end{pmatrix}, \quad x_{B \to A} = \frac{b}{2\bigl(1 + (1 + a)^2\bigr)}\begin{pmatrix} 2 + a \\ 2 + a + a^2 \end{pmatrix}, \quad \mathcal{F}_{\nabla_{\min}}(\square_{a,b})(0, 0) = \frac{a b}{2\bigl(1 + (1 + a)^2\bigr)} \begin{pmatrix} 1 \\ -(1 + a) \end{pmatrix}
   ```
   で一意に与えられる。特に $`a \neq 0, b \neq 0`$ の限り常に $`\mathcal{F}_{\nabla_{\min}}(\square_{a,b})(0,0) \neq 0`$ である。
2. **（離散整数格子 $`R = \mathbb{Z}`$ 上のドリフトと撤去後の 0 次 Fitting 退化軌跡への到達）** $`(a, b) = (1, 10)`$ では全段階が厳密に整数最小解 $`x_{A \to B} = (4, 2)^\top \in \mathbb{Z}^2`$ と $`x_{B \to A} = (3, 4)^\top \in \mathbb{Z}^2`$（ドリフト $`(1, -2)^\top`$、成分別合成 $`(4, 4)^\top`$ で $`2\cdot 4 + 4 = 12 \neq 10`$ の欠陥）を取る。さらに $`\ell_1 = (1, 10)`$ から $`\ell_0 = (0, 0)`$ へ完全撤去すると一意な整数最小解 $`r_!(f_!(0,0)) = (1, -1)^\top \neq (0,0)^\top`$ が残り、補助 Law $`(u - 1)w - t_3 = 0`$ を連立させた相対ヤコビ行列 $`J_w = (u - 1)`$ が初期点 $`(0,0,0)`$ の階数 $`1`$（可逆）からヒステリシス点 $`(1,-1,0)`$ の階数 $`0`$（0 次 Fitting 退化軌跡 $`V(u-1)`$、全体ヤコビ行列も階数 $`2 \to 1`$）へ低下する。
3. **（連続極限と O'Neill リーマン沈め込み水平曲率の厳密一致）** $`(a, b) \to (0, 0)`$ の極限は
   ```math
   \lim_{(a, b) \to (0, 0)} \frac{\mathcal{F}_{\nabla_{\min}}(\square_{a,b})(0, 0)}{a b} \;=\; \frac{1}{4}\begin{pmatrix} 1 \\ -1 \end{pmatrix}
   ```
   を与える。これは滑らかな部分多様体 $`M = \{(t_1, t_2, u, z) \in \mathbb{R}^4 \mid (1+t_1)u + z - t_2 = 0\}`$ から基底 $`B = \mathbb{R}^2_{t_1, t_2}`$ へのリーマン沈め込み（分裂計量 $`g_M = \pi^* g_B \oplus (du^2 + dz^2)|_{\mathcal{V}}`$）における基底ベクトル場 $`X = \partial_{t_1}, Y = \partial_{t_2}`$ の水平持ち上げ $`X^h, Y^h`$ の O'Neill 反対称化水平曲率 $`\Omega_{\mathcal{H}}(\partial_{t_1}, \partial_{t_2})|_{(0,0;0,0)} = 2 A_{X^h} Y^h|_{(0,0;0,0)} = [X^h, Y^h]^v|_{(0,0;0,0)} = \frac{1}{4}(1, -1)^\top`$ と厳密に一致する。

**証明.**
**(1), (2)** 基準点 $`x_*`$ から超平面 $`n(t_1)^\top x = t_2`$（$`n(t_1) = (1+t_1, 1)^\top`$）への直交射影 $`\hat{x} = x_* + \frac{t_2 - n(t_1)^\top x_*}{1 + (1+t_1)^2} n(t_1)`$ を両経路に逐次適用すれば $`x_A = (0,0)^\top \to x_{A\to B}`$ および $`x_B = (b/2, b/2)^\top \to x_{B\to A}`$ の有理式と差の閉形式が直接得られる。$`(a,b) = (1,10)`$ では全中間・終点の有理大域最小点が $`\mathbb{Z}^2`$ に属するためそのまま整数最小解となり、$`r_!(4,2) = (4,2)^\top - \frac{4+2}{2}(1,1)^\top = (1,-1)^\top`$ において $`J_w = (u-1) = (0)`$、$`\mathrm{Fitt}_0(\mathrm{coker}\,J_{(u,z,w)}) = (u-1, w) = (0)`$ となる。

**(3)** $`M`$ の大域座標 $`(t_1, t_2, u)`$（$`z = t_2 - (1+t_1)u`$）において垂直フレームは $`V = \partial_u = (0, 0, 1, -(1+t_1))^\top`$ であり、ファイバー計量 $`du^2 + dz^2`$ に関する水平直交条件 $`0 = \dot{u} - (1+t_1)(\dot{t}_2 - u\dot{t}_1 - (1+t_1)\dot{u})`$ から $`\beta(t_1) := \frac{1+t_1}{1+(1+t_1)^2}`$ として水平持ち上げ $`X^h = \partial_{t_1} - \beta(t_1)u\,\partial_u`$, $`Y^h = \partial_{t_2} + \beta(t_1)\,\partial_u`$ が決まる。Lie 括弧を計算すると $`\mu = 1 + t_1`$ として

```math
[X^h, Y^h] = \bigl(\beta'(t_1) + \beta(t_1)^2\bigr)\frac{\partial}{\partial u} = \frac{(1 - \mu^2) + \mu^2}{(1 + \mu^2)^2}\frac{\partial}{\partial u} = \frac{1}{\bigl(1 + (1 + t_1)^2\bigr)^2}\frac{\partial}{\partial u} \in \Gamma(\mathcal{V})
```

となり、原点 $`(0,0;0,0)`$ で $`\frac{1}{(1+1)^2}(1, -1)^\top = \frac{1}{4}(1, -1)^\top`$ となって離散極限と完全に一致する。□

---

### 3.4 計量普遍平坦性と有効セパレータの一意確定・単模 SNF 条件の必要十分同値

**設定3.4a（整数格子上のセパレータ分解と局所強凸二次計量族）.**
閉被覆分解 $`K = U \cup_{\Sigma_{\mathrm{sep}}} V`$（極小セパレータ $`\Sigma_{\mathrm{sep}} = U \cap V`$）上で非共有内部変位格子 $`X_U = \mathbb{Z}^{n_U}`$, $`X_V = \mathbb{Z}^{n_V}`$ と共有セパレータ格子 $`Z_{\mathrm{sep}} = \mathbb{Z}^{n_{\mathrm{sep}}}`$ を取り、整数仕様 $`\ell \in \mathcal{L}(\mathbb{Z})`$（有効仕様次元 $`\dim\mathcal{L}_{\mathrm{eff}} \ge 2`$）における局所 Law を $`D_U x_U + F_U(\ell) z_{\mathrm{sep}} = r_U(\ell)`$, $`D_V x_V + F_V(\ell) z_{\mathrm{sep}} = r_V(\ell)`$ とする。

大域有理緩和解を持つ有理整合な整数仕様の全体を $`\mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ とし、飽和内部消去（$`\Lambda_U := \mathrm{im}_{\mathbb{Q}}(D_U) \cap \mathbb{Z}^{m_U}`$ に対し $`r_U(\ell) - F_U(\ell) z_{\mathrm{sep}} \in \Lambda_U`$, $`V`$ 側も同様に $`\Lambda_V := \mathrm{im}_{\mathbb{Q}}(D_V) \cap \mathbb{Z}^{m_V}`$）とセパレータ上の同型群 $`\mathcal{G}_{\mathrm{sep}}`$ が定める $`\mathbb{Z}`$ 上の有効セパレータ実現スタックを $`\mathcal{M}_\ell^{\mathrm{eff}}(\Sigma_{\mathrm{sep}})`$ と置く。

さらに**仕様族の変動豊富性**として、セパレータ点を固定したまま $`\mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ が内部飽和格子商 $`\Lambda_U / \mathrm{im}_{\mathbb{Z}}(D_U)`$ および $`\Lambda_V / \mathrm{im}_{\mathbb{Z}}(D_V)`$ のすべての剰余類を実現し、かつ圏 $`\mathcal{L}`$ が有効セパレータ方向に沿う 2 段合成遷移射と一時ピン留めレトラクション射を含むとする。

一般位置の正定値対称行列対 $`Q = (Q_U, Q_V)`$ が定める局所分離強凸二次計量 $`c_Q = (\Delta x_U, \Delta z_{\mathrm{sep}}) Q_U (\Delta x_U, \Delta z_{\mathrm{sep}})^\top + (\Delta x_V, \Delta z_{\mathrm{sep}}) Q_V (\Delta x_V, \Delta z_{\mathrm{sep}})^\top`$ の全体を $`\mathcal{Q}_{\mathrm{loc}}^{\mathrm{gen}}(K)`$ と書く。

**定理3.4（計量普遍平坦性と有効セパレータの一意確定・単模 SNF 条件の必要十分同値）.**
設定3.4aの下で、次の 3 性質の連言を**計量普遍な無調整合流**と呼ぶ：
1. すべての計量 $`Q \in \mathcal{Q}_{\mathrm{loc}}^{\mathrm{gen}}(K)`$ の下で、有理整合する全整数仕様 $`\ell \in \mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ が大域整数格子へ持ち上げ可能である；
2. セパレータ上の全 2-単体 Lax 障害・離散曲率・撤去ヒステリシスが恒等消滅する（$`\pi_{\mathrm{sep}}(\sigma_{f,g}^Q) = 0,\ \pi_{\mathrm{sep}}(\mathcal{F}_{\nabla_Q}) = 0,\ \pi_{\mathrm{sep}}(\mathcal{H}_{f,r}^Q) = 0`$）；
3. ホモトピー引き戻しが無調整で一意に貼り合わさり、内部直積変更が可換となる。

計量普遍な無調整合流が成立するための**必要十分条件**は、次の 2 条件がともに成り立つことである：
- **(I) 有効セパレータ・ファイバーの $`\mathbb{Z}`$ 上の一意確定性（0-切断・相対接空間零・非空単一整数成分）**：有理整合する全整数仕様 $`\ell \in \mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ で $`\mathcal{M}_\ell^{\mathrm{eff}}(\Sigma_{\mathrm{sep}})(\mathbb{Z})`$ が 0-切断（$`\pi_r = 0,\ \forall r \ge 1`$）、$`\mathcal{L}`$ 上の相対接空間が零（$`\dim_{\mathbb{Q}} H^0(\mathbb{T}_{\mathcal{M}^{\mathrm{eff}}(\Sigma_{\mathrm{sep}})/\mathcal{L}, \ell}) = 0`$）、かつ $`\mathbb{Z}`$-値連結成分が非空単一（$`\lvert\pi_0(\mathcal{M}_\ell^{\mathrm{eff}}(\Sigma_{\mathrm{sep}})(\mathbb{Z}))\rvert = 1`$；特に飽和消去後の有効セパレータ結合行列の非零 Smith 単因子もすべて $`1`$）であること；
- **(II) 内部消去行列の Smith 標準形単模性**：$`D_U: \mathbb{Z}^{n_U} \to \mathrm{im}_{\mathbb{Q}}(D_U) \cap \mathbb{Z}^{m_U}`$ および $`D_V: \mathbb{Z}^{n_V} \to \mathrm{im}_{\mathbb{Q}}(D_V) \cap \mathbb{Z}^{m_V}`$ の全非零 Smith 単因子が $`1`$ であること。

**証明.**
**十分性（(I)$`+`$(II) $`\implies`$ 無調整合流）：** (I) より各有理整合整数仕様 $`\ell \in \mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ で有効セパレータの整数実現は一意な可縮整数点 $`\{\zeta(\ell)\} \subseteq Z_{\mathrm{sep}}(\mathbb{Z}) / \mathcal{G}_{\mathrm{sep}}`$ に確定する。そのため、いかなる計量 $`Q`$ の下でもセパレータ射影された終点は常に $`\zeta(\ell)`$ に一致して ② が恒等成立し、ホモトピー引き戻しも可縮底 $`*`$ 上の直積に退化して内部変更時は $`\Delta z_{\mathrm{sep}} = 0`$ 下で計量が $`\Delta x_U^\top Q_{UU}\Delta x_U + \Delta x_V^\top Q_{VV}\Delta x_V`$ に完全分離するため ③ が従う。さらに飽和部分格子 $`\Lambda_U = \mathrm{im}_{\mathbb{Q}}(D_U) \cap \mathbb{Z}^{m_U} \cong \mathbb{Z}^{k_U}`$ に対し (II) より $`P_U D_U \widetilde{Q}_U = (I_{k_U}\ 0)`$ と単模対角化されるため $`r_U(\ell) - F_U(\ell)\zeta(\ell) \in \Lambda_U = D_U(\mathbb{Z}^{n_U})`$, $`V`$ 側も同様となって大域整数解が存在し ① が従う。

**必要性（対偶による構成的証明）：**
1. **(II) が破れるとき**：たとえば $`D_U: \mathbb{Z}^{n_U} \to \Lambda_U`$ の最大単因子が $`d_{k_U} > 1`$（$`P_U D_U \widetilde{Q}_U = \mathrm{diag}(d_1, \dots, d_{k_U})`$）ならば、セパレータ固定のまま内部整数要求を $`\Delta r_U = P_U^{-1} e_{k_U} \in \Lambda_U`$ 動かすと有理緩和解 $`\frac{1}{d_{k_U}}\widetilde{Q}_U e_{k_U} \in \mathbb{Q}^{n_U}`$ は存在するが、整数格子では第 $`k_U`$ 成分が $`d_{k_U} y_{k_U} = 1`$ となって解を持たず ① が破綻する。
2. **(I) の 0-切断性が破れるとき**：$`\pi_r(\mathcal{M}_{\ell_0}^{\mathrm{eff}}(\Sigma_{\mathrm{sep}}), \bar{z}) \neq 0`$（$`r \ge 1`$）なら引き戻しの貼り合わせファイバーが非可縮（$`r=1`$ で $`\mathrm{Aut}(\bar{z})`$-torsor が複数元を持つ）となり ③ が破綻する。
3. **(I) の相対接空間零条件が破れるとき（セパレータ自由方向 $`v \neq 0`$ の存在）**：定数係数線形系であっても、仕様で $`s_1: 0 \xrightarrow{f} 1 \xrightarrow{g} 2`$ と動く横断方向と自由方向 $`s_2 \in \mathbb{Z}`$ の 2 次元部分格子上に正定値整数計量
   ```math
   Q_{\mathrm{tilt}} := \begin{pmatrix} 2 & -3 \\ -3 & 9 \end{pmatrix} \succ 0 \qquad \bigl(c_{Q_{\mathrm{tilt}}}(\Delta s_1, \Delta s_2) = 2\Delta s_1^2 - 6\Delta s_1\Delta s_2 + 9\Delta s_2^2 = \Delta s_1^2 + (3\Delta s_2 - \Delta s_1)^2\bigr)
   ```
   を入れると、1 段ずつでは $`(3\Delta s_2 - 1)^2`$ の一意整数最小解 $`\Delta s_2 = 0`$ が選ばれて $`f_!(0,0) = (1,0),\ g_!(f_!(0,0)) = (2,0)`$ となる一方、直接合成 $`g \circ f`$（$`\Delta s_1 = 2`$）では $`(3\Delta s_2 - 2)^2`$ の一意最小解が $`\Delta s_2 = 1`$ となって $`(g \circ f)_!(0,0) = (2,1) \neq (2,0)`$、すなわち $`\pi_{\mathrm{sep}}(\sigma_{f,g}^{Q_{\mathrm{tilt}}}(0,0)) \neq 0`$ が生じる（また有効 2 パラメータ族上では正規直交化計量の下で定理3.3 に帰着し有理・整数の双方で $`\mathcal{F}_\nabla \neq 0, \mathcal{H}_{f,r} \neq 0`$ が生じる）。
4. **(I) の非空単一整数成分条件が破れるとき**：ある $`\ell \in \mathcal{L}_{\mathrm{adm}}(\mathbb{Z})`$ で $`\lvert\pi_0(\mathcal{M}_\ell^{\mathrm{eff}}(\Sigma_{\mathrm{sep}})(\mathbb{Z}))\rvert = 0`$（例：セパレータ方程式 $`2z_{\mathrm{sep}} = 1`$）ならば大域整数解が存在せず ① が破綻し、$`\lvert\pi_0\rvert \ge 2`$ で相異なる孤立整数点 $`z^{(0)} \neq z^{(1)}`$ があれば $`z^{(1)}`$ を通る一時制約の導入・撤去で $`r_!(f_!(z^{(0)})) = z^{(1)} \neq z^{(0)}`$ となり ② が破綻する。□

---

### 3.5 古典ブローアップの標数 $`2`$ 基底変換における不一致と $`\mathbb{Z}`$ 上の Kempf 解消による最小横断数の減少

**命題3.5（古典ブローアップの $`\mathbb{Z} \to \mathbb{F}_2`$ 基底変換における不一致と Khan–Rydh 導来ブローアップの可換性）.**
$`X = \mathrm{Spec}\,A`$, $`A := \mathbb{Z}[x, y] / (2x - y^2)`$ と閉部分スキーム $`Z = V(x, y) \subset X`$ に対し：
1. 古典 Rees 代数による古典ブローアップ $`\mathrm{Bl}_Z^{\mathrm{cl}}(X) = \mathrm{Proj}(\bigoplus_{d \ge 0} I^d t^d)`$ を先に取ってから標数 $`2`$ の原点 $`\mathfrak{m}_2 = (2, x, y)`$ へ制限したファイバーは $`\mathbb{P}^1_{\mathbb{F}_2}`$（**Krull 次元 $`1`$**）であるのに対し、先に $`\mathbb{Z} \to \mathbb{F}_2`$ で基底変換した $`X_{\mathbb{F}_2} = \mathrm{Spec}(\mathbb{F}_2[x, y]/(y^2))`$ を $`Z_{\mathbb{F}_2} = V(x, y)`$ で古典ブローアップした原点ファイバーは $`\mathrm{Proj}(\mathbb{F}_2[T_1, T_2]/(T_2^2)) \cong \mathrm{Spec}(\mathbb{F}_2[\varepsilon]/(\varepsilon^2))`$（**Krull 次元 $`0`$**）となり、古典ブローアップは基底変換と可換でない。
2. animated 可換環の $`\infty`$-圏 $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ における Khan–Rydh の $`\mathbb{Z}`$-次数付き拡張 Rees 代数 $`\mathcal{R}^{\mathrm{ext}}_{Z^{\mathrm{der}}/X} := A \otimes^{\mathbf{L}}_{\mathbb{Z}[u_1, u_2]} \mathbb{Z}[t^{-1}, T_1, T_2]`$（$`u_i \mapsto t^{-1}T_i`$）による導来ブローアップ $`\mathrm{Bl}_{Z^{\mathrm{der}}}^{\mathrm{der}}(X)`$ は、$`\mathbb{Z} \to \mathbb{F}_2`$ を含む任意の射 $`X' \to X`$ に沿う導来基底変換と厳密に可換である。

**証明.**
**(1)** モニック多項式 $`y^2 - 2x`$ による除算から $`A \cong \mathbb{Z}[\frac{1}{2}y^2, y] \subset \mathbb{Q}[y]`$ は整域である。全射 $`\Phi: \mathbb{Z}[x, y][T_1, T_2] \twoheadrightarrow R_I(A)`$（$`T_1 \mapsto \frac{1}{2}y^2 t,\ T_2 \mapsto y t`$）の核の $`d`$ 次斉次元 $`F = \sum_{j=0}^d \sum_{a,b} \gamma_{j,a,b} x^a y^b T_1^j T_2^{d-j} \in \ker\Phi`$ を展開して各 $`m \in \{0,\dots,d\}`$ の $`y^{d+m} t^d`$ 係数に $`2^m`$ を掛けると、$`(a,b) \neq (0,0)`$ なる全項で $`m - (j + a) \ge 1`$ となるため $`\gamma_{m,0,0} \equiv 0 \pmod 2`$、すなわち $`\ker\Phi \subseteq (2, x, y)`$ が従う。

よって $`R_I(A) \otimes_A \mathbb{F}_2 \cong \mathbb{F}_2[T_1, T_2]`$ であり、その $`\mathrm{Proj}`$ は $`\mathbb{P}^1_{\mathbb{F}_2}`$（Krull 次元 $`1`$）となる。一方 $`A_{\mathbb{F}_2} = \mathbb{F}_2[x,y]/(y^2)`$ では $`T_2^2 = y^2 t^2 = 0`$ が成り立ち、原点ファイバーは $`\mathrm{Proj}(\mathbb{F}_2[T_1, T_2]/(T_2^2)) = D_+(T_1) = \mathrm{Spec}(\mathbb{F}_2[\varepsilon]/(\varepsilon^2))`$（Krull 次元 $`0`$）となる。

**(2)** 導来テンソル積（ホモトピー pushout）の結合律 $`(A \otimes^{\mathbf{L}}_{\mathbb{Z}[u]} \mathbb{Z}[t^{-1}, T]) \otimes^{\mathbf{L}}_A A' \simeq A' \otimes^{\mathbf{L}}_{\mathbb{Z}[u]} \mathbb{Z}[t^{-1}, T]`$ から直ちに従う。□

**定理3.6（行列式スキームの Kempf 解消・構造層の導来順像同値・不能証拠の最小横断数の減少）.**
整数 $`p, q \ge 1`$, $`1 \le r \le \min(p, q)`$ に対し、$`\mathbb{Z}`$ 上の階数 $`\le r`$ の行列式スキーム $`X_{p, q, \le r} := \mathrm{Spec}\bigl(\mathbb{Z}[M_{ab}]_{1\le a\le p, 1\le b\le q} / I_{r+1}(M)\bigr)`$ に階数 $`r`$ の中間対象 $`I`$ を導入して $`M = U V`$ と分解し、片側最大階数のフレーム開集合 $`V \in \mathrm{St}(r, q)_{\mathbb{Z}}`$ 上で $`\mathrm{GL}_{r, \mathbb{Z}}`$-商を取る。このとき：
1. **（Kempf Grassmann ベクトル束解消）** $`\mathrm{GL}_{r, \mathbb{Z}}`$-作用は厳密に自由であり、商スキームは Grassmann スキーム $`\mathrm{Gr}(r, q)_{\mathbb{Z}}`$ 上の普遍階数 $`r`$ 部分束 $`\mathcal{S}_r \subset \mathcal{O}_{\mathrm{Gr}(r, q)_{\mathbb{Z}}}^{\oplus q}`$ の $`p`$ 重直和の全空間
   ```math
   \widetilde{X}_{p, q, r} \;:=\; \mathrm{Tot}\Bigl(\mathcal{S}_r^{\oplus p} \xrightarrow{\;p_{\mathrm{Gr}}\;} \mathrm{Gr}(r, q)_{\mathbb{Z}}\Bigr) \;\xrightarrow{\;\pi_{\mathrm{Kempf}}\;}\; X_{p, q, \le r}
   ```
   に同型となる。$`\widetilde{X}_{p, q, r}`$ は $`\mathrm{Spec}\,\mathbb{Z}`$ 上至るところ滑らか（余接複体の Tor 振幅 $`[0, 0]`$、相対次元 $`r(p + q - r)`$）であり、$`\pi_{\mathrm{Kempf}}`$ は固有かつ双有理である。
2. **（構造層の導来順像同値と外部セパレータ上の正則関数関係の保存）** $`D_{\mathrm{qc}}(X_{p, q, \le r})`$ において構造層の引き戻しは擬同型
   ```math
   \mathcal{O}_{X_{p, q, \le r}} \;\xrightarrow{\;\sim\;}\; \mathbf{R}\pi_{\mathrm{Kempf}, *}\mathcal{O}_{\widetilde{X}_{p, q, r}}
   ```
   を与え、$`X_{p, q, \le r}`$ を経由する任意の外部アフィンセパレータ上の大域正則関数関係は $`\pi_{\mathrm{Kempf}}`$ の前後で不変に保たれる。
3. **（不能証拠の支持ハイパーグラフにおける最小横断数の減少と累積費用差の最小逆転回数 $`K^*`$）** 体 $`k`$ 上の階数 $`r = 1`$ の基準点 $`M^{(0)} = (u_a^{(0)} v_b^{(0)}) \in (k^\times)^{p \times q}`$ において、直結表示 $`K_{\mathrm{dir}}`$ と中間対象経由表示 $`K_{\mathrm{hub}}`$（候補辺総数は $`\lvert\mathsf{E}(K_{\mathrm{dir}})\rvert = pq \to \lvert\mathsf{E}(K_{\mathrm{hub}})\rvert = p + q`$ へ減少）上の第11章 定理11.8 における不能証拠の支持ハイパーグラフ $`\mathcal{H}_o`$ の最小横断数 $`\tau(\mathcal{H}_o)`$ を比較すると、単一終点 $`b_0`$ の非零変更要求 $`o^{\mathrm{single}}`$ に対して
   ```math
   \tau\bigl(\mathcal{H}_{o^{\mathrm{single}}}(K_{\mathrm{dir}})\bigr) = p \;\longrightarrow\; \tau\bigl(\mathcal{H}_{o^{\mathrm{single}}}(K_{\mathrm{hub}})\bigr) = 1
   ```
   へと減少し、全 $`q`$ 終点の非零一斉変更要求 $`o^{\mathrm{all}} = \sum_{b=1}^q \sum_{a=1}^p (u_a^{(0)}\Delta v_b)\mathbf{e}_{a,b}`$（$`\forall b,\ \Delta v_b \neq 0`$）に対しても
   ```math
   \tau\bigl(\mathcal{H}_{o^{\mathrm{all}}}(K_{\mathrm{dir}})\bigr) = pq \;\longrightarrow\; \tau\bigl(\mathcal{H}_{o^{\mathrm{all}}}(K_{\mathrm{hub}})\bigr) = \min\!\Bigl(q,\; p + q - \max_{\lambda \in k^\times}\bigl\lvert\{b \mid \Delta v_b = \lambda v_b^{(0)}\}\bigr\rvert\Bigr) \;\le\; q
   ```
   （変化比 $`\Delta v_b / v_b^{(0)}`$ が相異なるとき $`pq \to q`$、一様スケーリング $`\Delta v_b = c v_b^{(0)}`$ のとき $`pq \to \min(p, q)`$；一般の可解要求でも常に $`\tau \le p + q - 1`$）へと減少して、許容変更幅 $`1 \le b < p`$ のもとでも単一終点変更が修復可能となる。
   解消の導入費用 $`C_{\mathrm{init}} > 0`$ と第 $`k`$ 回変更における費用減少量 $`\Delta c_k = \Delta c_0 + \gamma k`$（$`\Delta c_0 \ge 0,\ \gamma \ge 0,\ (\Delta c_0, \gamma) \neq (0, 0)`$）に対し、累積費用減少量が $`C_{\mathrm{init}}`$ 以上となる最小回数 $`K^*`$ は、$`A := \gamma/2,\ B := \Delta c_0 + \gamma/2`$ としてゼロ除算を含まない統一閉形式
   ```math
   K^* \;=\; \left\lceil \frac{2 C_{\mathrm{init}}}{B + \sqrt{B^2 + 4 A C_{\mathrm{init}}}} \right\rceil
   ```
   （特に $`\gamma > 0`$ のときは $`\bigl\lceil(-B + \sqrt{B^2 + 4 A C_{\mathrm{init}}})/(2A)\bigr\rceil`$、定常削減 $`\gamma = 0,\ \Delta c_0 > 0`$ のときは $`\lceil C_{\mathrm{init}} / \Delta c_0 \rceil`$）で厳密に与えられる。

**証明.**
**(1)** $`V \in \mathrm{St}(r, q)(R)`$ は $`V^\top: R^r \hookrightarrow R^q`$ が分裂単射であることと同値ゆえ $`gV = V \implies g = I_r`$ となって作用は自由であり、行空間 $`S_r = \mathrm{im}(V^\top) \in \mathrm{Gr}(r, q)(R)`$ と $`m_a = u_a V \in S_r`$（$`1 \le a \le p`$）の組が軌道 $`[(U, V)]`$ と全単射対応して $`\mathrm{Tot}(\mathcal{S}_r^{\oplus p})`$ を与える。$`\mathrm{Gr}(r, q)_{\mathbb{Z}}`$ は $`\mathbb{Z}`$ 上滑らか固有、$`\mathcal{S}_r^{\oplus p}`$ は階数 $`pr`$ の局所自由層であり、開稠密軌跡 $`X_{p, q, =r}`$ 上で行空間が一意に定まるため固有双有理である。

**(2)** アフィン束射影 $`p_{\mathrm{Gr}}`$ に沿う順像より $`H^i(\widetilde{X}_{p,q,r}, \mathcal{O}) \cong \bigoplus_{d \ge 0} H^i(\mathrm{Gr}(r, q)_{\mathbb{Z}}, \mathrm{Sym}^d((\mathcal{S}_r^\vee)^{\oplus p}))`$ である。

特に $`r = 1`$ では $`\mathrm{Gr}(1, q)_{\mathbb{Z}} = \mathbb{P}^{q-1}_{\mathbb{Z}}`$, $`\mathcal{S}_1 = \mathcal{O}(-1)`$, $`\mathrm{Sym}^d(\mathcal{O}(1)^{\oplus p}) \cong \mathcal{O}(d)^{\oplus \binom{p+d-1}{d}}`$ であり、$`\mathbb{Z}`$ 上の射影空間の標準コホモロジー消滅 $`H^i(\mathbb{P}^{q-1}_{\mathbb{Z}}, \mathcal{O}(d)) = 0`$（$`\forall d \ge 0, i \ge 1`$）と Segre 同型 $`\bigoplus_{d \ge 0} H^0(\mathbb{P}^{q-1}_{\mathbb{Z}}, \mathcal{O}(d)) \otimes \mathbb{Z}[u]_d \cong \mathbb{Z}[u_a v_b] \cong A_{p,q,\le 1}`$ から直接従う（一般の $`r`$ でも優ウェイト Schur 束の Kempf 消滅定理と Cohen–Macaulay 行列式環 $`A_{p,q,\le r}`$ の $`R_1 + S_2`$ 正規性からすべての $`i \ge 1`$ の消滅と $`i = 0`$ の同型が従う）。

**(3)** $`K_{\mathrm{dir}}`$ では $`o^{\mathrm{single}} = \sum_{a=1}^p (u_a^{(0)}\Delta v_{b_0})\mathbf{e}_{a, b_0}`$ に対し双対汎関数 $`\mathbf{e}_{a, b_0}^*`$（$`1 \le a \le p`$）が互いに素な $`p`$ 個の単元の極小不能範囲 $`\{e_{a, b_0}\}`$ を生成するため $`\tau = p`$（$`o^{\mathrm{all}}`$ では全 $`pq`$ 成分が非零ゆえ $`\tau = pq`$）となる。

一方 $`K_{\mathrm{hub}}`$ では候補辺微分像 $`B_{e_a^P} = \sum_{b=1}^q v_b^{(0)}\mathbf{e}_{a,b}`$ と $`B_{e_b^Q} = \sum_{a=1}^p u_a^{(0)}\mathbf{e}_{a,b}`$ の核が $`\mathrm{GL}_1`$ ゲージ関係 $`\sum_a u_a^{(0)} B_{e_a^P} - \sum_b v_b^{(0)} B_{e_b^Q} = 0`$ で 1 次元に張られるため、$`o^{\mathrm{single}} = \Delta v_{b_0} B_{e_{b_0}^Q} \neq 0`$ は単一辺 $`\{e_{b_0}^Q\}`$ で解けて $`\tau = 1`$ となり、$`o^{\mathrm{all}} = \sum_{b=1}^q \Delta v_b B_{e_b^Q}`$ の全線形修復解 $`(\alpha_a, \beta_b) = (\lambda u_a^{(0)}, \Delta v_b - \lambda v_b^{(0)})`$（$`\lambda \in k`$）の最小台濃度（定理11.8 により $`\tau`$ に一致）は $`\lambda = 0`$ の $`q`$ と $`\lambda \in k^\times`$ の $`p + q - \lvert\{b \mid \Delta v_b = \lambda v_b^{(0)}\}\rvert`$ の最小値で与えられる。

また累積減少量 $`\sum_{k=1}^K (\Delta c_0 + \gamma k) = A K^2 + B K \ge C_{\mathrm{init}}`$（$`K > 0`$ で狭義単調増加）の唯一の正根は、$`\gamma > 0`$ では二次方程式の正根を有理化した $`2 C_{\mathrm{init}} / (B + \sqrt{B^2 + 4 A C_{\mathrm{init}}})`$, $`\gamma = 0\ (A = 0, B = \Delta c_0 > 0)`$ では線形解 $`C_{\mathrm{init}} / \Delta c_0 = 2 C_{\mathrm{init}} / (2 B)`$ で一致し、その天井関数として $`K^*`$ の統一閉形式を得る。□

---

### 3.6 単模分離部分表示の外部費用不変性・下流個別補正の移行費用・導来ファイバー積の 1 次障害次元公式

**定理3.7（単模分離部分表示における外部最小修復費用の不変性・下流個別補正の移行費用・導来ファイバー積の 1 次障害次元公式）.**
次の三主張が成り立つ。

1. **（単模セパレータで分離された部分表示における外部最小修復費用の不変性：$`\Delta c_{\mathrm{ext}}(q) \equiv 0`$）** $`\mathbb{Z}`$ 上の分解 $`K = K_{\mathrm{leaf}} \cup_{\Sigma_{\mathrm{sep}}} K_{\mathrm{ext}}`$ において、部分表示 $`K_{\mathrm{leaf}}`$（内部は常時許容辺のみ）とその正規化表示 $`K_{\mathrm{leaf}}^{\mathrm{norm}}`$ が同一の有効セパレータ関係 $`R_{\mathrm{leaf}} = R_{\mathrm{leaf}}^{\mathrm{norm}} \subseteq Z_{\mathrm{sep}}(\mathbb{Z})`$ を定め、双方の内部消去行列 $`D_{\mathrm{leaf}}`$ および $`D_{\mathrm{leaf}}^{\mathrm{norm}}`$ の全非零 Smith 単因子が $`1`$（したがって各有効セパレータ整数点上で $`\mathbb{Z}`$-解へ分裂全射で持ち上げ可能）であるとする。このとき外部候補辺 $`\mathsf{E}_{\mathrm{ext}} \subseteq K_{\mathrm{ext}}`$ の費用 $`c_{\mathrm{ext}}`$ と任意の外部変更要求 $`q \in \mathcal{Q}_{\mathrm{ext}}`$ に対し、外部最小修復費用の差は
   ```math
   \Delta c_{\mathrm{ext}}(q) := c_{\mathrm{ext},\min}(K_{\mathrm{leaf}} \cup K_{\mathrm{ext}};\, q) - c_{\mathrm{ext},\min}(K_{\mathrm{leaf}}^{\mathrm{norm}} \cup K_{\mathrm{ext}};\, q) \;\equiv\; 0
   ```
   と恒等的に消滅する（したがって正の内部置換費用 $`C_{\mathrm{rep}} > 0`$ を回収する有限回数は存在せず $`K^* = +\infty`$ となる）。
2. **（下流の個別補正に伴う移行費用の線形増大と一時接続の必要性）** 上流 $`A`$ の非零欠陥 $`z_A = z^* + \varepsilon`$（$`\varepsilon \neq 0`$, 上流修復費用 $`C_A > 0`$）に対し、$`m \ge 1`$ 個の下流 $`B_1, \dots, B_m`$（$`y_i = z_A + w_i = z^*`$）へ個別補正 $`w_i = -\varepsilon`$（各導入費用 $`c_B > 0`$・各撤去費用 $`c_B > 0`$）を加えた系を考える。
   このとき次の 3 主張が成立する。
   - **①** 標準関係 $`w_{m+1} = 0`$ を持つ新規下流 $`B_{m+1}`$ との連立系は解集合が空となる。
   - **②** 独立切替空間 $`\sigma = (\sigma_0, \sigma_1, \dots, \sigma_m) \in \{0, 1\}^{m+1}`$（$`z_A(\sigma) = z^* + \sigma_0\varepsilon,\ w_i(\sigma) = -\sigma_i\varepsilon`$ と置き、$`1`$ が欠陥・個別補正の残存、$`0`$ が修復・撤去済みを表す）の全 $`2^{m+1}`$ 状態のうち $`2^{m+1} - 2`$ 状態が不整合となる。特に上流単独修復 $`(0, 1, \dots, 1)`$ では全下流に逆符号欠陥 $`z^* - \varepsilon`$ が発生する。
   - **③** 解集合を空にせず 1 成分ずつ無補正状態 $`(0, \dots, 0)`$ へ移行するには一時並走接続（費用 $`C_{\mathrm{bridge}} > 0`$）が不可欠であり、個別補正の導入から無補正状態への完全復帰までに要する最小総ライフサイクル費用は $`C_{\mathrm{total}} = C_A + 2 m c_B + C_{\mathrm{bridge}} > C_A`$ となる（既に個別補正が導入された状態からの残余移行費用のみでも $`C_A + m c_B + C_{\mathrm{bridge}} > C_A`$ となる）。
3. **（連結グラフに沿う $`L`$ 個の空間の導来ファイバー積における 1 次障害次元公式）** 体 $`k`$ 上の $`L \ge 1`$ 個の滑らかな空間 $`\mathcal{M}_1, \dots, \mathcal{M}_L`$、$`d`$ 次元の滑らかな共通基底空間 $`\mathcal{B}`$ への射 $`\pi_a: \mathcal{M}_a \to \mathcal{B}`$（点 $`x_a`$ における各微分像 $`\mathrm{im}(d\pi_{a, x_a}) = W \subseteq T_b\mathcal{B}`$ が共通余次元 $`r := d - \dim_k W`$ を持つ）、および頂点集合 $`\{1, \dots, L\}`$ 上の連結多重グラフ $`G_{\mathrm{br}}`$ をなす $`m_{\mathrm{br}} \ge L - 1`$ 本の整合等式 $`\pi_{t(e)}(x_{t(e)}) = \pi_{s(e)}(x_{s(e)})`$ を取る。これらが定める導来ファイバー積 $`\mathcal{M}_{\mathrm{coex}}`$ において、基準点 $`x = (x_1, \dots, x_L)`$ の 1 次接障害空間の次元は厳密に
   ```math
   \dim_k H^1\bigl(\mathbb{T}_{\mathcal{M}_{\mathrm{coex}}, x}\bigr) \;=\; (L - 1) r + \bigl(m_{\mathrm{br}} - (L - 1)\bigr) d
   ```
   で与えられる。

**証明.**
**(1)** $`D_{\mathrm{leaf}}`$ の全非零単因子が $`1`$ であるため $`D_{\mathrm{leaf}}: X_{\mathrm{leaf}}(\mathbb{Z}) \twoheadrightarrow \Lambda_{\mathrm{leaf}}`$ は $`\mathbb{Z}`$ 上分裂全射であり、外部修復 $`h_{\mathrm{ext}}`$ の大域持ち上げ可否は $`h_{\mathrm{ext}}|_{\Sigma_{\mathrm{sep}}} \in R_{\mathrm{leaf}} = R_{\mathrm{leaf}}^{\mathrm{norm}}`$ のみで決まり内部変数は $`c_{\mathrm{ext}}`$ に寄与しないため最小費用が全 $`q`$ で一致する。

**(2)** $`y_i(\sigma) = z^* + (\sigma_0 - \sigma_i)\varepsilon = z^* \iff \sigma_i = \sigma_0`$ より整合状態は $`(0,\dots,0)`$ と $`(1,\dots,1)`$ の 2 個のみ（Hamming 距離 $`m + 1 \ge 2`$）であり、1 ビット更新では到達不能ゆえ一時接続費用 $`C_{\mathrm{bridge}}`$ と初期導入 $`m c_B`$ ＋上流修復 $`C_A`$ ＋全下流撤去 $`m c_B`$ の和 $`C_A + 2mc_B + C_{\mathrm{bridge}}`$ が必要となる。

**(3)** 導来引き戻しの Mayer–Vietoris 完全三角より $`H^1(\mathbb{T}_{\mathcal{M}_{\mathrm{coex}}, x}) \cong \mathrm{coker}(\partial_{\mathrm{br}})`$ であり、$`\partial_{\mathrm{br}} = g \circ f`$ は $`f = \bigoplus_{a=1}^L d\pi_{a, x_a}: \bigoplus_a T_{x_a}\mathcal{M}_a \to V^{\oplus L}`$（$`V = T_b\mathcal{B}`$, $`\mathrm{im}(f) = W^{\oplus L}`$）と連結グラフ $`G_{\mathrm{br}}`$ の単体的余微分 $`g = d^0_{G_{\mathrm{br}}}: V^{\oplus L} \to V^{\oplus m_{\mathrm{br}}}`$（$`\ker(g) = \Delta(V)`$, $`\dim_k \mathrm{coker}(g) = (m_{\mathrm{br}} - (L - 1))d`$）に分解する。合成余核の短完全列 $`0 \to V^{\oplus L}/(W^{\oplus L} + \Delta(V)) \to \mathrm{coker}(g \circ f) \to \mathrm{coker}(g) \to 0`$ において $`W^{\oplus L} \cap \Delta(V) = \Delta(W)`$ より第 1 項の次元は $`Ld - (L\dim W + d - \dim W) = (L - 1)(d - \dim W) = (L - 1)r`$ となり、両端を加えて公式を得る。□

---

### 3.7 相対余接複体の推移完全三角と準正則拡張の上界不等式 $`\Delta E + \Delta G \le k`$

**定理3.8（余接推移完全三角と準正則拡張における変形自由度・障害解消数の上界不等式 $`\Delta E + \Delta G \le k`$）.**
体 $`k`$ 上の滑らかな仕様基底 $`\mathcal{L}`$（基準点 $`\ell_0`$）上で、導来 Artin 商スタック $`\pi: \mathcal{M} = [\mathbb{R}Z(F)/G] \to \mathcal{L}`$ から拡張 $`\widetilde{\pi}: \widetilde{\mathcal{M}} = [\mathbb{R}Z(\widetilde{F})/\widetilde{G}] \to \mathcal{L}`$ への埋め込み $`i: \mathcal{M} \hookrightarrow \widetilde{\mathcal{M}}`$ が次の 3 条件を満たすとする：
- 前商の閉埋め込み $`\mathbb{R}Z(F) \hookrightarrow \mathbb{R}Z(\widetilde{F})`$ が準正則（すなわち余接複体 $`\mathbb{L}_{\mathbb{R}Z(F)/\mathbb{R}Z(\widetilde{F}), x_0}`$ が次数 $`-1`$ に集中し $`H^2(\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}, x_0}) = 0`$；たとえば同一の制約束上で状態空間を相対次元 $`k`$ だけ滑らかに拡張する場合、または新規制約が新規変数に関して横断的な場合）であり、正味仮想次元増分が $`k := \mathrm{vdim}(\mathbb{R}Z(\widetilde{F})/\mathcal{L}) - \mathrm{vdim}(\mathbb{R}Z(F)/\mathcal{L}) > 0`$ である；
- 対称群が閉部分群埋め込み $`G \hookrightarrow \widetilde{G}`$（$`\mathfrak{g} \hookrightarrow \widetilde{\mathfrak{g}}`$ 単射、次元増分 $`\Delta d_G := \dim_k(\widetilde{\mathfrak{g}}/\mathfrak{g}) \ge 0`$）である；
- 相対接空間の誘導射 $`H^0(di): H^0(\mathbb{T}_{\mathcal{M}/\mathcal{L}, x_0}) \hookrightarrow H^0(\mathbb{T}_{\widetilde{\mathcal{M}}/\mathcal{L}, \tilde{x}_0})`$ が単射である。

1 次実現可能要求部分空間 $`\mathcal{E}(\mathcal{M}) := \mathrm{im}(d\pi_0: H^0(\mathbb{T}_{\mathcal{M}, x_0}) \to T_{\ell_0}\mathcal{L})`$ に対し、可解要求次元増分・1 次障害解消数・相対接自由度増分・有効新規対称軌道次元を

```math
\begin{aligned}
\Delta E &:= \dim_k \mathcal{E}(\widetilde{\mathcal{M}}) - \dim_k \mathcal{E}(\mathcal{M}), & \Delta O &:= \dim_k H^1(\mathbb{T}_{\mathcal{M}/\mathcal{L}, x_0}) - \dim_k H^1(\mathbb{T}_{\widetilde{\mathcal{M}}/\mathcal{L}, \tilde{x}_0}), \\
\Delta G &:= \dim_k H^0(\mathbb{T}_{\widetilde{\mathcal{M}}/\mathcal{L}, \tilde{x}_0}) - \dim_k H^0(\mathbb{T}_{\mathcal{M}/\mathcal{L}, x_0}), & d_G^{\mathrm{eff}} &:= \Delta d_G - \bigl(\dim_k H^{-1}(\mathbb{T}_{\widetilde{\mathcal{M}}/\mathcal{L}, \tilde{x}_0}) - \dim_k H^{-1}(\mathbb{T}_{\mathcal{M}/\mathcal{L}, x_0})\bigr)
\end{aligned}
```

と置くと：
1. **（変形自由度と障害解消数の上界不等式）** 相対余接複体の推移完全三角 $`\mathbf{L}i^*\mathbb{L}_{\widetilde{\mathcal{M}}/\mathcal{L}} \to \mathbb{L}_{\mathcal{M}/\mathcal{L}} \to \mathbb{L}_{\mathcal{M}/\widetilde{\mathcal{M}}} \xrightarrow{+1}`$ から $`d_G^{\mathrm{eff}} \ge 0`$ とともに次の不等式が成立する：
   ```math
   \Delta E \ge 0, \qquad \Delta G \ge 0, \qquad \Delta E + \Delta G \;\le\; \Delta O + \Delta G \;=\; k - d_G^{\mathrm{eff}} \;\le\; k.
   ```
2. **（滑らかな射影を経由する拡張の全 Artin 次数における退化）** $`\Delta d_G = 0`$ のもとで拡張 Law が切断付き滑らか射影 $`\rho: \widetilde{X} \to X`$（相対次元 $`k`$）を経由して $`\widetilde{F}(\tilde{x}, t) = F(\rho(\tilde{x}), t)`$ と分解するならば、$`\Delta E = \Delta O = 0,\ \Delta G = k`$ となり、**任意の**局所 Artin $`k`$-代数 $`(A, \mathfrak{m}_A)`$ 上で実現可能な高次要求変形の集合は元の $`\mathcal{M}`$ から一切増えず、ファイバー方向の不定性 $`\mathfrak{m}_A^{\oplus k}`$ のみが増加する。

**証明.**
**(1)** 双対接複体の推移完全三角 $`\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}, x_0} \to \mathbb{T}_{\mathcal{M}/\mathcal{L}, x_0} \xrightarrow{di} \mathbb{T}_{\widetilde{\mathcal{M}}/\mathcal{L}, \tilde{x}_0} \xrightarrow{+1}`$ において、$`\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}, x_0} \simeq [\mathfrak{h}_{\mathrm{new}} \xrightarrow{\psi_{\mathrm{new}}} k^k]`$ は次数 $`[0, 1]`$ に集中する。$`H^0(di)`$ の単射性と $`H^2(\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}}) = 0`$ より $`H^1(di)`$ は全射であり、長完全列の中央短完全列 $`0 \to \mathrm{coker}(H^0(di)) \to H^1(\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}}) \to \ker(H^1(di)) \to 0`$ から $`\Delta O + \Delta G = \dim_k H^1(\mathbb{T}_{\mathcal{M}/\widetilde{\mathcal{M}}}) = k - \mathrm{rank}(\psi_{\mathrm{new}}) = k - d_G^{\mathrm{eff}} \le k`$ を得る。

さらに基底 $`\mathcal{L}`$ 上の Kodaira–Spencer 障害射の可換性 $`\kappa_{\widetilde{\mathcal{M}}} = H^1(di) \circ \kappa_{\mathcal{M}}`$ より $`\mathcal{E}(\mathcal{M}) = \ker(\kappa_{\mathcal{M}}) \subseteq \ker(\kappa_{\widetilde{\mathcal{M}}}) = \mathcal{E}(\widetilde{\mathcal{M}})`$、かつ誘導射 $`\mathcal{E}(\widetilde{\mathcal{M}})/\mathcal{E}(\mathcal{M}) \hookrightarrow \ker(H^1(di))`$ が単射となるため $`0 \le \Delta E \le \Delta O`$ が従う。

**(2)** $`\widetilde{\mathcal{M}} \simeq \mathcal{M} \times^h_X \widetilde{X}`$ は $`\mathcal{L}`$ 上のレトラクション $`r: \widetilde{\mathcal{M}} \to \mathcal{M}`$（$`r \circ i \simeq \mathrm{id}_{\mathcal{M}}`$）を持つため、任意の局所 Artin 環 $`A`$ 値要求変形の持ち上げ存在は $`i`$ と $`r`$ の往復により完全一致し、$`\Delta E = \Delta O = 0 \implies \Delta G = k`$ となる。□

**例3.8a（射影分解 $`\Delta E = 0, \Delta G = k`$ と横断的拡張 $`\Delta E = 1, \Delta G = 0`$ の対比）.**
過拘束系 $`F(z; t_1, t_2) = (z - t_1, z - t_2)^\top = 0`$（$`\dim\mathcal{E}(\mathcal{M}) = 1`$, ヤコビ余核双対ベクトル $`\omega = (1, -1)`$）に対し、滑らかな射影を経由する拡張 $`\widetilde{F}_{\mathrm{proj}} = (z + \sum_{j=1}^k w_j - t_1, z + \sum_{j=1}^k w_j - t_2)^\top`$ は $`\Delta E = 0, \Delta G = k`$ となる一方、余核双対ベクトルに横断的に結合する拡張 $`\widetilde{F}_{\mathrm{split}} = (z - t_1, z + w - t_2)^\top`$（$`k = 1`$）はヤコビ行列 $`\begin{pmatrix}1 & 0 \\ 1 & 1\end{pmatrix}`$ を可逆化して $`\Delta E = +1, \Delta G = 0`$（上界等号 $`1 + 0 = 1`$）を達成する。

---

## 4. Janus（ヤヌス：開閉 Recollement 双対とシフト・シンプレクティック構造）

本節では、開世界の部分観測・空間分割に伴う整数ねじれの保持・局所不変な変換の集約障害・冗長制約系における 2 次障害と退化軌跡の分類・余分な既約成分におけるヤコビ階数低下と非全射層射のコホモロジー分解を、双方向のホモロジー完全列とシフト・シンプレクティック導来幾何によって統一的に特徴づける定理群（**Janus** と定義する）を証明する。これにより第20章 20.5節（構成20.8–例20.10）および 20.10節の空間粗視化・セパレータ比較理論を多重焦点・$`\mathbb{Z}`$-ねじれ保存双対へ拡張するとともに、問題6.11 課題 (2) 後半および問題20.12 課題 (3) に接続する標数 $`2`$ 有限エタールねじれ実現を与える。

### 4.1 観測・未観測の開閉 Recollement $`(\mathcal{U}_{\mathrm{obs}}, \mathcal{Z}_{\mathrm{unobs}})`$ と三値判定の単調性

**設定4.1a（観測・未観測の開閉 Recollement と Fracture ホモトピー引き戻し正方形）.**
小 site $`(\mathcal{C}, \mathcal{T})`$ 上の層 $`\infty`$-トポスを $`\mathcal{X} := \mathrm{Shv}(\mathcal{C}, \mathcal{T})`$ とし、$`\mathcal{X}`$ 上の $`\mathbb{Z}`$-加群スペクトル（導来アーベル層）の安定 $`\infty`$-圏を $`\mathbf{Mod}_{\mathbb{Z}}(\mathcal{X}) \simeq \mathrm{Shv}(\mathcal{C}; \mathbf{D}(\mathbb{Z}))`$ と書く。観測済み領域を分類する $`(-1)`$-切断対象（部分終対象）$`U_{\mathrm{obs}} \hookrightarrow 1_{\mathcal{X}}`$ を固定すると、開部分 $`\infty`$-トポス $`j_{\mathrm{obs}}: \mathcal{U}_{\mathrm{obs}} := \mathcal{X}_{/U_{\mathrm{obs}}} \hookrightarrow \mathcal{X}`$ と、その閉補部分 $`\infty`$-トポス

```math
\mathcal{Z}_{\mathrm{unobs}} \;:=\; \bigl\{\mathcal{G} \in \mathcal{X} \;\big|\; \mathcal{G} \times U_{\mathrm{obs}} \xrightarrow{\;\sim\;} U_{\mathrm{obs}}\bigr\} \;\xhookrightarrow{\;i_{\mathrm{unobs}}\;}\; \mathcal{X}
```

が定まる（Artin–Grothendieck–Verdier, Lurie *HTT* §7.3.2, *HA* §A.8）。不安定層 $`\mathcal{X}`$ 上では随伴列 $`j_{\mathrm{obs},!} \dashv j_{\mathrm{obs}}^* \dashv \mathbf{R}j_{\mathrm{obs},*}`$（$`\infty`$-トポスの右随伴順像をホモトピー型への導来作用を明示して $`\mathbf{R}j_{\mathrm{obs},*}`$ と記す）および $`i_{\mathrm{unobs}}^* \dashv i_{\mathrm{unobs},*}`$ が、安定圏 $`\mathbf{Mod}_{\mathbb{Z}}(\mathcal{X})`$ 上では 6 関手 Recollement

```math
j_{\mathrm{obs},!} \;\dashv\; j_{\mathrm{obs}}^* \;\dashv\; \mathbf{R}j_{\mathrm{obs},*}, \qquad i_{\mathrm{unobs}}^* \;\dashv\; i_{\mathrm{unobs},*} \;\dashv\; i_{\mathrm{unobs}}^!
```

が成立する。これらは自然同値 $`j_{\mathrm{obs}}^* j_{\mathrm{obs},!} \xrightarrow{\sim} \mathrm{id}`$、$`\mathrm{id} \xrightarrow{\sim} j_{\mathrm{obs}}^* \mathbf{R}j_{\mathrm{obs},*}`$、$`i_{\mathrm{unobs}}^* i_{\mathrm{unobs},*} \xrightarrow{\sim} \mathrm{id}`$、（安定圏で）$`\mathrm{id} \xrightarrow{\sim} i_{\mathrm{unobs}}^! i_{\mathrm{unobs},*}`$、および消滅条件 $`j_{\mathrm{obs}}^* i_{\mathrm{unobs},*} \simeq 1_{\mathcal{U}_{\mathrm{obs}}}`$（安定圏では $`j_{\mathrm{obs}}^* i_{\mathrm{unobs},*} \simeq 0`$、また不安定層では $`i_{\mathrm{unobs},*}(\varnothing_{\mathcal{Z}_{\mathrm{unobs}}}) \simeq U_{\mathrm{obs}} = j_{\mathrm{obs},!}(1_{\mathcal{U}_{\mathrm{obs}}})`$）を満たす。さらに任意の対象 $`\mathcal{F} \in \mathcal{X}`$（および任意の複体 $`\mathcal{F} \in \mathbf{Mod}_{\mathbb{Z}}(\mathcal{X})`$）は、次の **Fracture ホモトピー引き戻し正方形**

```math
\begin{array}{ccc}
\mathcal{F} & \xrightarrow{\;\;\eta_j\;\;} & \mathbf{R}j_{\mathrm{obs},*} j_{\mathrm{obs}}^* \mathcal{F} \\[4pt]
\eta_i \downarrow\phantom{\eta_i} & & \phantom{i_*i^*\eta_j}\downarrow \\[4pt]
i_{\mathrm{unobs},*} i_{\mathrm{unobs}}^* \mathcal{F} & \xrightarrow[\;\;\theta_{\mathcal{F}}\;\;]{} & i_{\mathrm{unobs},*} i_{\mathrm{unobs}}^* \mathbf{R}j_{\mathrm{obs},*} j_{\mathrm{obs}}^* \mathcal{F}
\end{array}
```

によって標準同値

```math
\mathcal{F} \;\xrightarrow{\;\sim\;}\; i_{\mathrm{unobs},*} i_{\mathrm{unobs}}^* \mathcal{F} \;\times^h_{i_{\mathrm{unobs},*} i_{\mathrm{unobs}}^* \mathbf{R}j_{\mathrm{obs},*} j_{\mathrm{obs}}^* \mathcal{F}}\; \mathbf{R}j_{\mathrm{obs},*} j_{\mathrm{obs}}^* \mathcal{F}
```

として復元される。

**定義4.1b（4 軸の開世界精度半順序と三値判定）.**
第11章の型付きセル表示 $`K`$ と固定閉部分表示 $`P = K_{\mathrm{fix}}`$（候補辺 $`\mathsf{E}`$、常時許容辺 $`E_0`$）の上で、開世界の部分知識状態を 4 つ組

```math
\mathcal{G} \;=\; \bigl((X_0, \mathcal{F}_{\mathrm{exh}}),\; \mathcal{P}_{\mathrm{obs}},\; (\mathcal{L}, S),\; \mathcal{K}\bigr)
```

として定める。ここで $`X_0`$ は観測済み担体対象族、$`\mathcal{F}_{\mathrm{exh}}`$ は閉補空間との交差が空であると確認された網羅ファイバー族、$`\mathcal{P}_{\mathrm{obs}} = (U_{\mathrm{obs}}, s_{\mathrm{obs}})`$ は $`U_{\mathrm{obs}}`$ 上の部分観測切断、$`(\mathcal{L}, S)`$ は課された Law 族と変更許可範囲 $`S \subseteq \mathsf{E}`$、$`\mathcal{K} \subseteq Y = C_{\mathrm{fix}}^2`$ は許容残差錐である。二つの状態 $`\mathcal{G}, \mathcal{G}'`$ に対し、**開世界精度順序** $`\mathcal{G} \sqsubseteq \mathcal{G}'`$ を次の 4 条件の連言で定義する：
1. $`X_0 \subseteq X'_0`$、$`\mathcal{F}_{\mathrm{exh}} \subseteq \mathcal{F}'_{\mathrm{exh}}`$ であり、任意の $`F \in \mathcal{F}_{\mathrm{exh}}`$ について $`\mathcal{Z}'_{\mathrm{unobs}, F} \simeq *`$（既存の網羅ファイバーに未観測要素が追加されない）；
2. $`U_{\mathrm{obs}} \hookrightarrow U'_{\mathrm{obs}}`$ であり、制限 $`j_{\mathrm{obs}}^* s'_{\mathrm{obs}} \simeq s_{\mathrm{obs}}`$ が一致する；
3. $`\mathcal{L} \subseteq \mathcal{L}'`$ であり、対応する閉部分表示 $`K_C \subseteq K_{C'}`$ が固定部分の整合条件 $`P_{C'} \cap K_C \subseteq P_C`$（したがって $`K_{C,2} \setminus P_{C,2} \subseteq K_{C',2} \setminus P_{C',2}`$）を満たし、制限射 $`r^\bullet: C^\bullet_{C', S'} \to C^\bullet_{C, S}`$ が第11章 定理11.24の鎖整合条件 $`r^2 \delta_{C'} = \delta_C,\ r^2 d^1_{C'} = d^1_C r^1,\ r^1(C^1_{C', S'}) \subseteq C^1_{C, S}`$ を満たす；
4. $`r^2(\mathcal{K}') \subseteq \mathcal{K}`$ である。

対象ファイバー $`F \in \mathcal{X}`$ 上の充足層 $`\mathcal{S}_{\mathrm{sat}} \to F`$ と違反層 $`\mathcal{V}_{\mathrm{viol}} \to F`$ に対し、**三値判定**（第18章 18.2節 定義18.4・構成18.5；部分提示は定義18.1）を (I) **大域充足**：$`\Gamma_F(F, \mathcal{S}_{\mathrm{sat}}) \neq \varnothing`$、(II) **反証**：$`\Gamma_F(F, \mathcal{V}_{\mathrm{viol}}) \neq \varnothing`$ または相対修復複体の残存障害類 $`[\delta] \notin \pi_S(\mathcal{K})`$, (III) **未決**：上記いずれでもない状態、と定める。

**定理4.1（観測・未観測の開閉 Recollement と三値判定の単調性）.**
設定4.1aおよび定義4.1bの下で、次がすべて成り立つ。

1. **（制約の台の外側における直積分解）** Law 族 $`\mathcal{L}`$ の台（影響領域）が定める開部分トポスを $`j_{\mathrm{COI}}: \mathcal{U}_{\mathrm{COI}} \hookrightarrow \mathcal{X}`$、外部閉補トポスを $`i_{\mathrm{free}}: \mathcal{Z}_{\mathrm{free}} \hookrightarrow \mathcal{X}`$ とする。全状態層 $`\mathcal{M} \in \mathcal{X}`$ 上の充足層 $`\mathcal{S}_{\mathrm{sat}}(\mathcal{L}) \hookrightarrow \mathcal{M}`$ が外部閉補トポス上への導来順像に関して非結合条件 $`i_{\mathrm{free}}^* \mathbf{R}j_{\mathrm{COI},*} j_{\mathrm{COI}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L}) \simeq 1_{\mathcal{Z}_{\mathrm{free}}}`$ かつ $`i_{\mathrm{free}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L}) \simeq i_{\mathrm{free}}^* \mathcal{M}`$ を満たすならば、大域切断空間は標準ホモトピー同値
   ```math
   \Gamma\bigl(\mathcal{X},\, \mathcal{S}_{\mathrm{sat}}(\mathcal{L})\bigr) \;\xrightarrow{\;\sim\;}\; B_{\mathrm{law}} \times U_{\mathrm{free}}, \qquad B_{\mathrm{law}} := \Gamma\bigl(\mathcal{U}_{\mathrm{COI}},\, j_{\mathrm{COI}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L})\bigr), \quad U_{\mathrm{free}} := \Gamma\bigl(\mathcal{Z}_{\mathrm{free}},\, i_{\mathrm{free}}^* \mathcal{M}\bigr)
   ```
   により直積へ分解する。特に $`U_{\mathrm{free}} \neq \varnothing`$ のもとで $`U_{\mathrm{free}}`$ 上の任意の変形は $`B_{\mathrm{law}}`$ の非空性と全ホモトピー群 $`\pi_k(B_{\mathrm{law}})`$ を不変に保つ。
2. **（左随伴 $`j_{\mathrm{obs},!}`$ による反証切断と双対余層上の不能証拠の無条件保存）** 任意の開世界拡大 $`\mathcal{G} \sqsubseteq \mathcal{G}'`$ に対し、存在違反層 $`\mathcal{V}_{\mathrm{viol}}(\mathcal{G}) \hookrightarrow \mathcal{V}_{\mathrm{viol}}(\mathcal{G}')`$ 上の局所違反切断 $`w \in \Gamma(W, j_{\mathrm{obs}}^* \mathcal{V}_{\mathrm{viol}}(\mathcal{G}))`$（$`W \in \mathcal{U}_{\mathrm{obs}},\ W \not\simeq \varnothing`$）は、$`j_{\mathrm{obs},!}`$ の単射保持性と余単位単射 $`\varepsilon: j_{\mathrm{obs},!} j_{\mathrm{obs}}^* \mathcal{V}_{\mathrm{viol}} \hookrightarrow \mathcal{V}_{\mathrm{viol}}`$ を通じて $`\mathcal{G}'`$ 上の非空な違反切断を誘導する。
   同様に、閉部分表示 $`K_C`$ 上のアリアドネ範囲付き複体 $`C^\bullet_{C, S}`$ の双対鎖余層 $`\mathcal{D}_* := \mathrm{Hom}_{\mathbb{Z}}(C^\bullet_S, A_{\mathrm{coeff}})`$（または錐双対 $`\mathcal{K}^\vee`$）における局所不能証拠（第11章 定理11.24）$`\lambda \in \mathcal{D}_2(K_C)`$（順序アーベル群上の錐では $`(d_C^1)^\vee(\lambda) = 0,\ \lambda(\mathcal{K}_C) \ge 0,\ \lambda(\delta_C) < 0`$、一般係数群上の線形部分加群 $`\mathcal{K}_C`$ では $`(d_C^1)^\vee(\lambda) = 0,\ \lambda(\mathcal{K}_C) = 0,\ \lambda(\delta_C) \neq 0`$）は、零延長 $`j_{\mathrm{obs},!}(\lambda) = \lambda \circ r^2`$ により任意の拡大 $`\mathcal{G}'`$ の大域不能証拠へ単射的に移る。
3. **（大域充足持ち上げの必要十分条件としての閉因子可縮性）** 対象ファイバー $`F \in \mathcal{X}`$ に対し、スライス $`\infty`$-トポス $`\mathcal{X}_{/F}`$ 上の制限された開閉 Recollement を $`(\mathcal{U}_{\mathrm{obs}, F}, \mathcal{Z}_{\mathrm{unobs}, F})`$（$`U_{\mathrm{obs}, F} := U_{\mathrm{obs}} \times F \hookrightarrow F`$）とする。すべての許容充足対象 $`\mathcal{S}_{\mathrm{sat}} \in \mathcal{X}_{/F}`$ に対して、観測済み充足 $`\Gamma_F(F, \mathbf{R}j_{\mathrm{obs}, F, *} j_{\mathrm{obs}, F}^* \mathcal{S}_{\mathrm{sat}}) \neq \varnothing`$ が大域充足 $`\Gamma_F(F, \mathcal{S}_{\mathrm{sat}}) \neq \varnothing`$ を含意するための**必要十分条件**は、未観測閉部分トポス $`\mathcal{Z}_{\mathrm{unobs}, F}`$ が自明（$`\mathcal{Z}_{\mathrm{unobs}, F} \simeq *`$、点集合担体上では $`\mathcal{Z}_{\mathrm{unobs}} \cap F = \varnothing`$）となることである。

**証明.**
**(1)** $`(\mathcal{U}_{\mathrm{COI}}, \mathcal{Z}_{\mathrm{free}})`$ に対する設定4.1aの Fracture ホモトピー引き戻し正方形に、ホモトピー極限と可換する大域切断関手 $`\Gamma(\mathcal{X}, -): \mathcal{X} \to \mathcal{S}`$ を適用する。順像の随伴同値 $`\Gamma(\mathcal{X}, \mathbf{R}j_{\mathrm{COI},*} \mathcal{A}) \simeq \Gamma(\mathcal{U}_{\mathrm{COI}}, \mathcal{A})`$ および $`\Gamma(\mathcal{X}, i_{\mathrm{free},*} \mathcal{B}) \simeq \Gamma(\mathcal{Z}_{\mathrm{free}}, \mathcal{B})`$ より

```math
\Gamma\bigl(\mathcal{X},\, \mathcal{S}_{\mathrm{sat}}(\mathcal{L})\bigr) \;\simeq\; \Gamma\bigl(\mathcal{Z}_{\mathrm{free}},\, i_{\mathrm{free}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L})\bigr) \;\times^h_{\Gamma(\mathcal{Z}_{\mathrm{free}},\, i_{\mathrm{free}}^* \mathbf{R}j_{\mathrm{COI},*} j_{\mathrm{COI}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L}))}\; \Gamma\bigl(\mathcal{U}_{\mathrm{COI}},\, j_{\mathrm{COI}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L})\bigr)
```

を得る。仮定 $`i_{\mathrm{free}}^* \mathbf{R}j_{\mathrm{COI},*} j_{\mathrm{COI}}^* \mathcal{S}_{\mathrm{sat}}(\mathcal{L}) \simeq 1_{\mathcal{Z}_{\mathrm{free}}}`$ より底空間は終対象の大域切断 $`\Gamma(\mathcal{Z}_{\mathrm{free}}, 1_{\mathcal{Z}_{\mathrm{free}}}) \simeq *`$（可縮 1 点空間）であり、可縮底 $`*`$ 上のホモトピーファイバー積は直積 $`U_{\mathrm{free}} \times B_{\mathrm{law}} \simeq B_{\mathrm{law}} \times U_{\mathrm{free}}`$ と標準的に同値である。

**(2)** $`U_{\mathrm{obs}} \hookrightarrow 1_{\mathcal{X}}`$ は $`(-1)`$-切断対象であるから、左随伴 $`j_{\mathrm{obs},!}: \mathcal{X}_{/U_{\mathrm{obs}}} \to \mathcal{X}`$ は忘却関手 $`(W \to U_{\mathrm{obs}}) \mapsto W`$ で与えられ、単射と非始対象性（$`W \not\simeq \varnothing_{\mathcal{U}_{\mathrm{obs}}} \implies j_{\mathrm{obs},!} W \not\simeq \varnothing_{\mathcal{X}}`$）を保存する。また余単位射 $`\varepsilon_{\mathcal{V}}: j_{\mathrm{obs},!} j_{\mathrm{obs}}^* \mathcal{V} \simeq \mathcal{V} \times U_{\mathrm{obs}} \hookrightarrow \mathcal{V}`$ は単射であるから、合成射

```math
j_{\mathrm{obs},!} W \xrightarrow{\;j_{\mathrm{obs},!}(w)\;} j_{\mathrm{obs},!} j_{\mathrm{obs}}^* \mathcal{V}_{\mathrm{viol}}(\mathcal{G}) \xhookrightarrow{\;\varepsilon\;} \mathcal{V}_{\mathrm{viol}}(\mathcal{G}) \xhookrightarrow{\;\iota_{\mathcal{G}, \mathcal{G}'}\;} \mathcal{V}_{\mathrm{viol}}(\mathcal{G}')
```

は $`\mathcal{G}'`$ における非空領域上の違反切断を与える。

双対鎖余層 $`\mathcal{D}_*`$ についても、閉部分表示の包含 $`K_C \subseteq K_{C'}`$ と固定部分整合 $`K_{C,2} \setminus P_{C,2} \subseteq K_{C',2} \setminus P_{C',2}`$ により、次数 $`2`$ のコチェイン制限射 $`r^2: C^2_{C', \mathrm{fix}} \to C^2_{C, \mathrm{fix}}`$ は直和因子の座標射影ゆえ分裂全射であり、その双対である零延長 $`j_{\mathrm{obs},!}(\lambda) = \tilde{\lambda} := \lambda \circ r^2`$ は分裂単射である（なお次数 $`0, 1`$ の制限射 $`r^0, r^1`$ の全射性は不要である）。

第11章 定理11.24の鎖整合式 $`r^2 \delta_{C'} = \delta_C`$, $`r^2 d_{C'}^1 = d_C^1 r^1`$, $`r^1(C^1_{C', S'}) \subseteq C^1_{C, S}`$ および残差錐の縮小 $`r^2(\mathcal{K}') \subseteq \mathcal{K}_C`$ により、任意の $`h' \in C^1_{C', S'}`$ に対して $`((d_{C'}^1)^\vee \tilde{\lambda})(h') = \lambda(d_C^1(r^1 h')) = 0`$, 任意の $`y' \in \mathcal{K}'`$ に対して $`\tilde{\lambda}(y') = \lambda(r^2 y') \ge 0`$ かつ $`\tilde{\lambda}(\delta_{C'}) = \lambda(\delta_C) < 0`$（線形部分加群の場合は $`\tilde{\lambda}(\mathcal{K}') \subseteq \lambda(\mathcal{K}_C) = \{0\}`$ かつ $`\tilde{\lambda}(\delta_{C'}) = \lambda(\delta_C) \neq 0`$）が保たれる。

よって、もし $`y' := d_{C'}^1 h' + \delta_{C'} \in \mathcal{K}'`$ なる修復 $`h'`$ が存在すれば、錐の場合は $`0 \le \tilde{\lambda}(y') = \tilde{\lambda}(\delta_{C'}) = \lambda(\delta_C) < 0`$、線形部分加群の場合は $`0 = \tilde{\lambda}(y') = \tilde{\lambda}(\delta_{C'}) = \lambda(\delta_C) \neq 0`$ となっていずれも矛盾するため、$`\tilde{\lambda}`$ は $`\mathcal{G}'`$ でも有効な不能証拠である。

**(3)** スライストポス $`\mathcal{X}_{/F}`$ へ移ることで $`F = 1_{\mathcal{X}_{/F}}`$ として一般性を失わない。
- （十分性）$`\mathcal{Z}_{\mathrm{unobs}, F} \simeq *`$ ならば閉補トポスのすべての対象は終対象と同値ゆえ、任意の $`\mathcal{S}_{\mathrm{sat}} \in \mathcal{X}_{/F}`$ に対して $`i_{\mathrm{unobs}, F}^* \mathcal{S}_{\mathrm{sat}} \simeq * \simeq i_{\mathrm{unobs}, F}^* \mathbf{R}j_{\mathrm{obs}, F, *} j_{\mathrm{obs}, F}^* \mathcal{S}_{\mathrm{sat}}`$ となる。Fracture 正方形の大域切断において左辺の射 $`* \to *`$ はホモトピー同値であるため、その引き戻しである制限射 $`\Gamma_F(F, \mathcal{S}_{\mathrm{sat}}) \xrightarrow{\sim} \Gamma_F(F, \mathbf{R}j_{\mathrm{obs}, F, *} j_{\mathrm{obs}, F}^* \mathcal{S}_{\mathrm{sat}})`$ もホモトピー同値となり、右辺の非空性は左辺の非空性を導く。
- （必要性）対偶を示す。$`\mathcal{Z}_{\mathrm{unobs}, F} \not\simeq *`$ ならば始対象と終対象は同値でなく（$`\varnothing_{\mathcal{Z}_{\mathrm{unobs}, F}} \not\simeq 1_{\mathcal{Z}_{\mathrm{unobs}, F}}`$）、忠実かつ極限を保つ閉埋め込み $`i_{\mathrm{unobs}, F, *}`$ により $`U_{\mathrm{obs}, F} \simeq i_{\mathrm{unobs}, F, *}(\varnothing_{\mathcal{Z}_{\mathrm{unobs}, F}}) \not\simeq i_{\mathrm{unobs}, F, *}(1_{\mathcal{Z}_{\mathrm{unobs}, F}}) = F`$ である。
  許容充足対象として $`\mathcal{S}_{\mathrm{sat}} := j_{\mathrm{obs}, F, !}(1_{\mathcal{U}_{\mathrm{obs}, F}}) \simeq U_{\mathrm{obs}, F} \hookrightarrow F`$ を取ると、$`j_{\mathrm{obs}, F}^* \mathcal{S}_{\mathrm{sat}} \simeq 1_{\mathcal{U}_{\mathrm{obs}, F}}`$ より $`\Gamma_F(F, \mathbf{R}j_{\mathrm{obs}, F, *} j_{\mathrm{obs}, F}^* \mathcal{S}_{\mathrm{sat}}) \simeq * \neq \varnothing`$ が成り立つ一方、もし大域切断 $`s \in \mathrm{Map}_{/F}(F, U_{\mathrm{obs}, F})`$ が存在すれば単射 $`U_{\mathrm{obs}, F} \hookrightarrow F`$ の逆射を与えて $`U_{\mathrm{obs}, F} \simeq F`$ となり矛盾する。ゆえに $`\Gamma_F(F, \mathcal{S}_{\mathrm{sat}}) = \varnothing`$ となる。□

**反例4.1c（未観測の点を含む 2 点離散ファイバーにおける大域切断の空化）.**
離散 2 点空間 $`F = \{x_1, x_2\}`$ 上の集合層トポス $`\mathcal{X}_{/F} = \mathrm{Shv}(F) \simeq \mathrm{Set} \times \mathrm{Set}`$ において、開部分集合 $`U_{\mathrm{obs}} = \{x_1\}`$、閉補集合 $`Z_{\mathrm{unobs}} = \{x_2\} \neq \varnothing`$ を取り、充足層を $`\mathcal{S}_{\mathrm{sat}}(\{x_1\}) = \{*\}`$, $`\mathcal{S}_{\mathrm{sat}}(\{x_2\}) = \varnothing`$ と定める。

このとき $`\Gamma(U_{\mathrm{obs}}, j_{\mathrm{obs}}^* \mathcal{S}_{\mathrm{sat}}) = \{*\} \neq \varnothing`$ かつ $`(i_{\mathrm{unobs}}^* \mathbf{R}j_{\mathrm{obs},*} j_{\mathrm{obs}}^* \mathcal{S}_{\mathrm{sat}})(\{x_2\}) = 1_{\mathcal{U}_{\mathrm{obs}}}(\varnothing) = \{*\}`$ である一方、$`(i_{\mathrm{unobs}}^* \mathcal{S}_{\mathrm{sat}})(\{x_2\}) = \varnothing`$ であるため、Fracture 引き戻しの大域切断は $`\Gamma(F, \mathcal{S}_{\mathrm{sat}}) \cong \varnothing \times_{\{*\}} \{*\} = \varnothing`$ となる。閉補空間の空性確認 $`Z_{\mathrm{unobs}} \cap F = \varnothing`$ を欠いた部分充足からは大域充足は従わない。

---

### 4.2 空間的 Alexandrov Recollement $`(U_{\mathrm{ext}}, T)`$・$`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対・セパレータ相対外部複体 $`H^2(W, \Sigma_\partial)`$ のねじれとしての Smith 標準形合同（第20章 20.5節の多重焦点・$`\mathbb{Z}`$-ねじれ双対拡張）

**設定4.2a（有限セル複体の Alexandrov 位相と極小セパレータ $`\Sigma_\partial`$）.**
第11章の有限型付きセル表示 $`K`$ に面包含順序 $`\tau \le \sigma`$（$`\tau`$ が $`\sigma`$ の端点・構成経路・書換えに現れる関係からなる反射推移閉包）を入れ、上方閉集合を開集合とする **Alexandrov 位相空間** $`\lvert K\rvert_{\mathrm{Alex}}`$ を定める。各セル $`x \in K`$ は最小開近傍として開星近傍 $`U_x = \mathrm{st}_K(x) := \{\sigma \in K \mid x \le \sigma\}`$ を持ち、$`\lvert K\rvert_{\mathrm{Alex}}`$ の閉部分集合は下方閉部分集合、すなわち第11章の**閉部分表示**と全単射に対応する。閉部分表示 $`i_T: T \hookrightarrow \lvert K\rvert_{\mathrm{Alex}}`$ と外部開補集合 $`j_{\mathrm{ext}}: U_{\mathrm{ext}} := \lvert K\rvert_{\mathrm{Alex}} \setminus T \hookrightarrow \lvert K\rvert_{\mathrm{Alex}}`$ に対し、**極小セパレータ**を

```math
\Sigma_\partial \;:=\; T \cap \overline{U_{\mathrm{ext}}} \;=\; \bigl\{x \in T \;\big|\; \mathrm{st}_K(x) \cap U_{\mathrm{ext}} \neq \varnothing\bigr\}
```

と定義する。$`T`$ と閉包 $`\overline{U_{\mathrm{ext}}}`$ はともに閉集合ゆえ、$`\Sigma_\partial`$ は自動的に $`T`$ の閉部分表示（$`i_{\Sigma_\partial}: \Sigma_\partial \hookrightarrow T`$）となる。

**命題4.2b（3 頂点三角形における焦点普遍な粗視化の不可能性 —— 第20章 定理20.9・例20.10 の拡張）.**
3 頂点有向閉路 $`C_3 = (V_0 = \{0, 1, 2\},\ E_0 = \{0\to 1, 1\to 2, 2\to 0\})`$ に対し、次が成り立つ：
1. $`H^1(C_3; \mathbb{Q}) \cong \mathbb{Q}`$ を保存する極大安全商分割（第20章 構成20.8）は 3 通りの 2 頂点併合のみであり、回転自己同型群 $`\mathrm{Aut}(C_3) \cong \mathbb{Z}/3\mathbb{Z}`$ で固定される自然な極大安全商は存在しない。
2. 頂点数を真に減らす任意の全射商写像 $`q: V_0 \twoheadrightarrow \bar{V}`$（$`\lvert\bar{V}\rvert \le 2`$）と、それが定める第20章 構成20.8の商グラフ $`\bar{C}_3`$（同一商頂点へ写る両端点間の辺を縮約した有向グラフ）に対し、ある 2 頂点焦点 $`F = \{u, v\} \subset V_0`$（$`u \neq v`$）が存在して、相対 1 次コホモロジー比較射 $`H^1(\bar{C}_3, q(F); \mathbb{Z}) \to H^1(C_3, F; \mathbb{Z})`$ は同型にならない。すなわち、すべての焦点 $`F`$ に対して焦点相対障害を無損失で保存する、頂点数を真に減らした単一の構成20.8商グラフは 3 頂点三角形ですら存在しない。

**証明.**
(1) は第20章 定理20.9および例20.10による。(2) $`\lvert\bar{V}\rvert \le 2 < 3`$ より鳩の巣原理から $`q(u) = q(v) =: \bar{w}`$ なる $`u \neq v`$ が存在する。$`F := \{u, v\}`$ に対する対の長完全列

```math
0 \longrightarrow H^0(C_3; \mathbb{Z}) \longrightarrow H^0(F; \mathbb{Z}) \longrightarrow H^1(C_3, F; \mathbb{Z}) \longrightarrow H^1(C_3; \mathbb{Z}) \longrightarrow 0
```

において $`H^0(C_3; \mathbb{Z}) \cong \mathbb{Z}`$, $`H^0(F; \mathbb{Z}) \cong \mathbb{Z}^2`$, $`H^1(C_3; \mathbb{Z}) \cong \mathbb{Z}`$ より $`H^1(C_3, F; \mathbb{Z}) \cong \mathbb{Z}^2`$（階数 $`2`$）である。一方、商グラフ $`\bar{C}_3`$ では $`q(F) = \{\bar{w}\}`$ が 1 点集合となるため $`H^0(\bar{C}_3; \mathbb{Z}) \xrightarrow{\sim} H^0(\{\bar{w}\}; \mathbb{Z})`$ が同型となり、$`H^1(\bar{C}_3, \{\bar{w}\}; \mathbb{Z}) \cong H^1(\bar{C}_3; \mathbb{Z})`$ の階数は高々 $`1 < 2`$ にとどまる。□

**定理4.2（空間的 Alexandrov Recollement・セパレータ相対外部複体の $`H^2`$-ねじれによる SNF 合同復元・Leray 焦点商双対）.**
設定4.2aの下で、アーベル層の有界導来圏 $`\mathbf{D}^b(\mathrm{Ab}(\lvert K\rvert_{\mathrm{Alex}}))`$ において次が成り立つ。

1. **（極小セパレータ上の導来順像複体 $`\mathcal{C}^*_T`$ の自動局在）** 任意の外部制約複体 $`\mathcal{K}_{\mathrm{ext}} \in \mathbf{D}^b(\mathrm{Ab}(U_{\mathrm{ext}}))`$ に対し、閉部分表示 $`T`$ への制限導来順像複体を $`\mathcal{C}^*_T := i_T^* \mathbf{R}j_{\mathrm{ext},*} \mathcal{K}_{\mathrm{ext}} \in \mathbf{D}^b(\mathrm{Ab}(T))`$ と置く。このとき内部のすべてのセル $`x \in T \setminus \Sigma_\partial`$ において茎 $`(\mathcal{C}^*_T)_x \simeq 0`$ が恒等的に成り立ち、単位射 $`\mathcal{C}^*_T \xrightarrow{\sim} i_{\Sigma_\partial, *} i_{\Sigma_\partial}^* \mathcal{C}^*_T`$ は擬同型となる（各 $`x \in \Sigma_\partial`$ の茎は局所開星切断 $`\mathbf{R}\Gamma(\mathrm{st}_K(x) \cap U_{\mathrm{ext}}, \mathcal{K}_{\mathrm{ext}})`$ を与える）。
2. **（外部閉包のセパレータ相対複体 $`\mathcal{E}_{\mathrm{ext}}^\bullet`$ と普遍係数定理による全深さ Smith 標準形合同の無損失復元）** 外部閉包を $`W := \overline{U_{\mathrm{ext}}} \subseteq \lvert K\rvert_{\mathrm{Alex}}`$（$`K = T \cup_{\Sigma_\partial} W,\ T \cap W = \Sigma_\partial`$）と置く。セパレータ変数 $`x_\partial \in \mathbb{Z}^{N_\partial}`$ と外部全域 $`W \setminus \Sigma_\partial = U_{\mathrm{ext}}`$（$`\mathrm{st}_K(\Sigma_\partial)`$ 外の深さ $`\ge 2`$ の外部セルを含む）の整数変数 $`z \in \mathbb{Z}^{N_{\mathrm{ext}}}`$ を結ぶ線形整数 Law 系 $`B_\partial x_\partial - D_{\mathrm{ext}} z = 0`$（$`D_{\mathrm{ext}} \in \mathbb{Z}^{M_{\mathrm{ext}} \times N_{\mathrm{ext}}}`$）に対し、関係式双対から外部変数双対への自由鎖複体（ホモロジー次数 $`2, 1`$）を
   ```math
   P_{\mathrm{ext}, \bullet} \;=\; \bigl[\, P_2 = (\mathbb{Z}^{M_{\mathrm{ext}}})^\vee \;\xrightarrow{\;\partial_2 = D_{\mathrm{ext}}^\top\;}\; P_1 = (\mathbb{Z}^{N_{\mathrm{ext}}})^\vee \,\bigr]
   ```
   と定める（層引き戻しの単純な大域切断 $`\mathbf{R}\Gamma(\Sigma_\partial, \mathcal{C}^*_T)`$ は $`\mathrm{st}_K(\Sigma_\partial)`$ 外の外部セルを含まず複数点セパレータ上で共有外部面を重複計上するのに対し、外部開集合 $`U_{\mathrm{ext}}`$ を単一頂点へ縮約する商射に沿う対 $`(W, \Sigma_\partial)`$ の相対コチェイン複体は外部全域を重複なく集約する）。このとき：
   - **(2a)** 古典的 Zariski 消去（線形消去核 $`H_2(P_{\mathrm{ext},\bullet}) = \ker(D_{\mathrm{ext}}^\top) \cong \mathrm{Hom}_{\mathbb{Z}}(\mathrm{coker}\,D_{\mathrm{ext}}, \mathbb{Z})`$）は $`\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}/d_k\mathbb{Z}, \mathbb{Z}) = 0`$ のために $`\mathrm{coker}\,D_{\mathrm{ext}}`$ のねじれ成分をすべて消滅させる。
   - **(2b)** これに対し、セパレータ相対外部コチェイン複体 $`\mathcal{E}_{\mathrm{ext}}^\bullet := C^\bullet(W, \Sigma_\partial) = \mathbf{R}\mathrm{Hom}_{\mathbb{Z}}(P_{\mathrm{ext},\bullet}, \mathbb{Z}) = [\mathbb{Z}^{N_{\mathrm{ext}}} \xrightarrow{D_{\mathrm{ext}}} \mathbb{Z}^{M_{\mathrm{ext}}}]`$（コホモロジー次数 $`1, 2`$）の 2 次相対コホモロジー $`H^2(W, \Sigma_\partial) := H^2(\mathcal{E}_{\mathrm{ext}}^\bullet)`$ は、普遍係数分裂完全列
     ```math
     0 \longrightarrow \mathrm{Ext}^1_{\mathbb{Z}}\bigl(H_1(P_{\mathrm{ext},\bullet}),\, \mathbb{Z}\bigr) \longrightarrow H^2(W, \Sigma_\partial) \longrightarrow \mathrm{Hom}_{\mathbb{Z}}\bigl(H_2(P_{\mathrm{ext},\bullet}),\, \mathbb{Z}\bigr) \longrightarrow 0
     ```
     により、$`D_{\mathrm{ext}}`$ の非単元 Smith 標準形単因子 $`d_1 \mid d_2 \mid \cdots \mid d_s`$（$`d_k \ge 2`$）と $`r := M_{\mathrm{ext}} - \mathrm{rank}(D_{\mathrm{ext}})`$ を用いて
     ```math
     H^2(W, \Sigma_\partial) \;\cong\; \mathbb{Z}^r \;\oplus\; \bigoplus_{k=1}^s \mathbb{Z}/d_k\mathbb{Z}, \qquad H^2(W, \Sigma_\partial)_{\mathrm{tors}} \;\cong\; \mathrm{Ext}^1_{\mathbb{Z}}\bigl(H_1(P_{\mathrm{ext},\bullet}),\, \mathbb{Z}\bigr) \;\cong\; \bigoplus_{k=1}^s \mathbb{Z}/d_k\mathbb{Z}
     ```
     と同型になる。
     さらに $`x_\partial \in \mathbb{Z}^{N_\partial}`$ が外部全域の大域整数解 $`z \in \mathbb{Z}^{N_{\mathrm{ext}}}`$ を持つための必要十分条件は、相対コホモロジー連結射 $`\delta_\partial: \mathbb{Z}^{N_\partial} \xrightarrow{B_\partial} \mathbb{Z}^{M_{\mathrm{ext}}} \twoheadrightarrow H^2(W, \Sigma_\partial)`$ による誘導障害類 $`\delta_\partial(x_\partial) = [B_\partial x_\partial] \in H^2(W, \Sigma_\partial)`$ が零となることである。
     すなわち $`U D_{\mathrm{ext}} V = \mathrm{diag}(1,\dots,1, d_1,\dots,d_s, 0,\dots,0)`$（$`U \in \mathrm{GL}_{M_{\mathrm{ext}}}(\mathbb{Z}), V \in \mathrm{GL}_{N_{\mathrm{ext}}}(\mathbb{Z})`$）のもとで、自由成分の線形等式 $`(U B_\partial x_\partial)_j = 0`$（$`j > \mathrm{rank}\,D_{\mathrm{ext}}`$）と全ねじれ成分の剰余合同式 $`(U B_\partial x_\partial)_{m_0+k} \equiv 0 \pmod{d_k}`$（$`k = 1, \dots, s,\ m_0 = \mathrm{rank}\,D_{\mathrm{ext}} - s`$）が同時に成立することと同値である。
3. **（双対 Leray 焦点商 $`\mathcal{Q}^*_F`$ の無損失性と $`K_4`$ マイナーを含む場合の余単体的 Mayer–Vietoris 分解）** 焦点部分複体 $`F \subseteq K`$ に対し、外部 $`\lvert K\rvert_{\mathrm{Alex}} \setminus \mathrm{st}_K(F) = \bigsqcup_{\alpha=1}^c B_\alpha`$ の各連結成分 $`B_\alpha`$ を単一頂点 $`b_\alpha`$ へ縮約し $`\mathrm{st}_K(F)`$ 上で恒等となる連続商写像を $`p_F: \lvert K\rvert_{\mathrm{Alex}} \twoheadrightarrow \lvert K_F\rvert_{\mathrm{Alex}}`$ とし、任意の層複体 $`\mathcal{F} \in \mathbf{D}^b(\mathrm{Ab}(\lvert K\rvert_{\mathrm{Alex}}))`$ に対して **Leray 焦点商複体**を $`\mathcal{Q}^*_F := \mathbf{R}p_{F,*} \mathcal{F}`$ と定める。このとき標準擬同型
   ```math
   \mathbf{R}\Gamma\bigl(\lvert K\rvert_{\mathrm{Alex}},\, \mathcal{F}\bigr) \;\xrightarrow{\;\sim\;}\; \mathbf{R}\Gamma\bigl(\lvert K_F\rvert_{\mathrm{Alex}},\, \mathcal{Q}^*_F\bigr)
   ```
   が成立し、全次数のコホモロジー群と $`\mathbb{Z}`$-ねじれ群を無損失で保存する。さらに商 1-骨格 $`G_F`$ の木幅が $`\mathrm{tw}(G_F) \ge 3`$（$`K_4`$ マイナーを含む非直並列グラフ）であるとき、$`\lvert K_F\rvert_{\mathrm{Alex}}`$ の木幅 $`\le 2`$（平面直並列）な閉部分表示による有限閉被覆 $`\mathcal{W} = \{W_1, \dots, W_r\}`$（$`W_{a_0 \dots a_p} := W_{a_0} \cap \dots \cap W_{a_p}`$）を取れば、余単体的 Čech–Mayer–Vietoris 総複体への添加射
   ```math
   \mathcal{Q}^*_F \;\xrightarrow{\;\sim\;}\; \mathrm{Tot}\!\left(\prod_{a_0} i_{W_{a_0},*} i_{W_{a_0}}^* \mathcal{Q}^*_F \;\Longrightarrow\; \prod_{a_0 < a_1} i_{W_{a_0 a_1},*} i_{W_{a_0 a_1}}^* \mathcal{Q}^*_F \;\longrightarrow\; \cdots\right)
   ```
   は $`\mathbf{D}^b(\mathrm{Ab}(\lvert K_F\rvert_{\mathrm{Alex}}))`$ の擬同型であり、収束スペクトル系列 $`E_1^{p,q} = \bigoplus_{a_0 < \dots < a_p} H^q(W_{a_0 \dots a_p}, i_{W_{a_0 \dots a_p}}^* \mathcal{Q}^*_F) \Rightarrow H^{p+q}(\lvert K\rvert_{\mathrm{Alex}}, \mathcal{F})`$ を誘導する。

**証明.**
**(1)** Alexandrov 空間 $`\lvert K\rvert_{\mathrm{Alex}}`$ では各点 $`x \in K`$ が最小開近傍 $`\mathrm{st}_K(x)`$ を持つため、任意のアーベル層 $`\mathcal{G}`$ に対して茎関手と開星切断関手は一致する：$`\mathcal{G}_x = \varinjlim_{U \ni x} \mathcal{G}(U) = \Gamma(\mathrm{st}_K(x), \mathcal{G})`$。$`U_{\mathrm{ext}}`$ 上の単射分解 $`\mathcal{K}_{\mathrm{ext}} \xrightarrow{\sim} \mathcal{I}^\bullet`$ を取れば、任意の $`x \in T`$ における茎は

```math
\bigl(\mathcal{C}^*_T\bigr)_x \;\simeq\; \Gamma\bigl(\mathrm{st}_K(x),\, j_{\mathrm{ext},*} \mathcal{I}^\bullet\bigr) \;=\; \Gamma\bigl(\mathrm{st}_K(x) \cap U_{\mathrm{ext}},\, \mathcal{I}^\bullet\bigr) \;\simeq\; \mathbf{R}\Gamma\bigl(\mathrm{st}_K(x) \cap U_{\mathrm{ext}},\, \mathcal{K}_{\mathrm{ext}}\bigr)
```

となる。$`x \in T \setminus \Sigma_\partial`$ では定義から $`\mathrm{st}_K(x) \cap U_{\mathrm{ext}} = \varnothing`$ ゆえ $`(\mathcal{C}^*_T)_x \simeq \mathbf{R}\Gamma(\varnothing, \mathcal{K}_{\mathrm{ext}}) = 0`$ であり、単位射 $`\mathcal{C}^*_T \to i_{\Sigma_\partial,*} i_{\Sigma_\partial}^* \mathcal{C}^*_T`$ は全点の茎で同型を与えるため擬同型である。

**(2)** 完全列 $`\mathbb{Z}^{N_{\mathrm{ext}}} \xrightarrow{D_{\mathrm{ext}}} \mathbb{Z}^{M_{\mathrm{ext}}} \to \mathrm{coker}\,D_{\mathrm{ext}} \to 0`$ に左完全関手 $`\mathrm{Hom}_{\mathbb{Z}}(-, \mathbb{Z})`$ を施せば $`H_2(P_{\mathrm{ext},\bullet}) = \ker(D_{\mathrm{ext}}^\top) \cong \mathrm{Hom}_{\mathbb{Z}}(\mathrm{coker}\,D_{\mathrm{ext}}, \mathbb{Z})`$ を得る。Smith 標準形より $`\mathrm{coker}\,D_{\mathrm{ext}} \cong \mathbb{Z}^r \oplus \bigoplus_{k=1}^s \mathbb{Z}/d_k\mathbb{Z}`$ であり、$`\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}/d_k\mathbb{Z}, \mathbb{Z}) = 0`$（$`d_k \ge 2`$）ゆえねじれ単因子がすべて消滅して (2a) を得る。

一方、自由鎖複体 $`P_{\mathrm{ext},\bullet}`$ の導来双対 $`\mathbf{R}\mathrm{Hom}_{\mathbb{Z}}(P_{\mathrm{ext},\bullet}, \mathbb{Z})`$ は $`[C^1_{\mathrm{ext}} \xrightarrow{D_{\mathrm{ext}}} C^2_{\mathrm{ext}}]`$ で代表され、主イデアル整域 $`\mathbb{Z}`$ 上の普遍係数定理から主張の短完全列が従う。$`H_2(P_{\mathrm{ext},\bullet}) \cong \mathbb{Z}^r`$ は自由ゆえ完全列は分裂し、$`H_1(P_{\mathrm{ext},\bullet}) = \mathrm{coker}(D_{\mathrm{ext}}^\top) \cong \mathbb{Z}^{N_{\mathrm{ext}} - \mathrm{rank}\,D_{\mathrm{ext}}} \oplus \bigoplus_{k=1}^s \mathbb{Z}/d_k\mathbb{Z}`$ と $`\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/d_k\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}/d_k\mathbb{Z}`$ から $`\mathrm{Ext}^1_{\mathbb{Z}}(H_1(P_{\mathrm{ext},\bullet}), \mathbb{Z}) \cong \bigoplus_{k=1}^s \mathbb{Z}/d_k\mathbb{Z}`$ を得る。

また $`B_\partial x_\partial \in \mathrm{im}(D_{\mathrm{ext}}) \iff \delta_\partial(x_\partial) = [B_\partial x_\partial] = 0 \in \mathrm{coker}(D_{\mathrm{ext}}) = H^2(W, \Sigma_\partial)`$ であり、$`U, V`$ の単模性から自由成分の等式と各 $`d_k`$ を法とする剰余合同式の連言と同値になる。

**(3)** 逆像 $`p_F^*`$ は完全であるから右随伴 $`p_{F,*}`$ は単射層を保ち、$`\Gamma(\lvert K\rvert_{\mathrm{Alex}}, -) = \Gamma(\lvert K_F\rvert_{\mathrm{Alex}}, -) \circ p_{F,*}`$ の合成導来関手同値から $`\mathbf{R}\Gamma(\lvert K\rvert_{\mathrm{Alex}}, \mathcal{F}) \xrightarrow{\sim} \mathbf{R}\Gamma(\lvert K_F\rvert_{\mathrm{Alex}}, \mathcal{Q}^*_F)`$ が従う。

次に閉被覆 $`\mathcal{W} = \{W_1, \dots, W_r\}`$ について、任意の複体代表 $`\mathcal{G}^\bullet`$ の各点 $`x \in \lvert K_F\rvert_{\mathrm{Alex}}`$ における添加余単体的列の茎を取ると、$`I_x := \{a \mid x \in W_a\} \neq \varnothing`$ 上の単体的チェイン $`0 \to \mathcal{G}_x^\bullet \xrightarrow{\epsilon} \bigoplus_{a_0 \in I_x} \mathcal{G}_x^\bullet \xrightarrow{\delta^0} \bigoplus_{a_0 < a_1 \in I_x} \mathcal{G}_x^\bullet \to \cdots`$ に一致する。$`a_* := \min I_x`$ を固定した標準縮約ホモトピー $`(h^p\phi)_{b_0\dots b_{p-1}} := \phi_{a_* b_0\dots b_{p-1}}`$（$`a_* < b_0`$ のとき、$`a_* = b_0`$ では $`0`$）により全点の茎上で添加列は鎖ホモトピー零となり、$`\mathcal{Q}^*_F \xrightarrow{\sim} \mathrm{Tot}^\bullet(\mathcal{W}, \mathcal{Q}^*_F)`$ が擬同型となる。列フィルトレーションを取れば主張のスペクトル系列を得る。□

**反例4.2c（偶奇合同 $`x - 2z = 0`$ における古典 Zariski 消去の消失と $`H^2(W, \Sigma_\partial)_{\mathrm{tors}}`$ による復元）.**
セパレータ変数 $`x`$ と外部変数 $`z`$ を結ぶ単一の線形整数 Law $`x - 2z = 0`$ を考える。イデアル $`I = (x - 2z) \subset \mathbb{Z}[x, z]`$ に対し、全射準同型 $`\varphi: \mathbb{Z}[x, z] \twoheadrightarrow \mathbb{Z}[z]`$（$`\varphi(x) = 2z,\ \varphi(z) = z`$, $`\ker\varphi = I`$）の $`\mathbb{Z}[x]`$ への制限 $`p(x) \mapsto p(2z)`$ は整域 $`\mathbb{Z}`$ 上で単射ゆえ、古典 Zariski 消去イデアルは $`I \cap \mathbb{Z}[x] = (0)`$ となり、偶奇条件 $`x \equiv 0 \pmod 2`$ を完全に喪失する。

一方、$`D_{\mathrm{ext}} = (2): \mathbb{Z} \to \mathbb{Z}`$ に対する $`P_{\mathrm{ext},\bullet} = [\mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z}]`$ は $`H_2 = 0,\ H_1 = \mathbb{Z}/2\mathbb{Z}`$ を持ち、普遍係数定理により $`H^2(W, \Sigma_\partial) \cong \mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}`$ となって障害零化条件 $`\delta_\partial(x) = [x \bmod 2] = 0 \iff x \equiv 0 \pmod 2`$ を無損失復元する（深さ $`2`$ の外部連鎖 $`x_0 - z_1 = 0,\ z_1 - 2z_2 = 0`$ や 2 点セパレータ上の $`x_1 + x_2 - 2z = 0`$ でも同様に $`H^2(W, \Sigma_\partial) \cong \mathbb{Z}/2\mathbb{Z}`$ が大域偶奇条件を一意に復元する）。

---

### 4.3 出力・変位保存核 $`\mathscr{N}_\ell`$ の Giraud–Lurie 完全列・標数 $`2`$ の有限エタール閾値分散・統計的に独立な原因特定（問題6.11 課題 (2) 後半のねじれ実現構成）

**設定4.3a（局所出力保存変換群と出力・変位保存核の群層 $`\mathscr{N}_\ell`$）.**
出力観測領域の開被覆 $`\mathcal{U} = \{U_i\}_{i \in I}`$ を備えた層 $`\infty`$-トポス $`\mathcal{X}`$ において、許容状態変換の 0-切断な群対象（群層）$`\mathscr{G} \in \mathrm{Grp}(\mathrm{Disc}(\mathcal{X})) \subseteq \mathrm{Grp}(\mathcal{X})`$ を取る。秘匿水準 $`\ell`$ に対し、各局所観測領域上で水準 $`\le \ell`$ の公開出力を不変に保つ部分群層を $`\mathscr{K}_\ell \hookrightarrow \mathscr{G}`$ とし、水準 $`> \ell`$ の 0-切断な非公開変位群層 $`\mathscr{H}_\ell \in \mathrm{Grp}(\mathrm{Disc}(\mathcal{X}))`$ への群射を $`\tilde{\pi}_H: \mathscr{K}_\ell \to \mathscr{H}_\ell`$ とする。

$`\mathcal{X}`$ における有効全射・単射分解（Lurie *HTT* §6.2.3）による層化像を $`\mathscr{H}_\ell^{\mathrm{loc}} := \mathrm{im}^{\mathrm{sh}}(\tilde{\pi}_H) \hookrightarrow \mathscr{H}_\ell`$（**局所持ち上げ可能な変位層**：各開領域 $`U_i`$ 単体では公開出力を不変に保つ局所変換へ持ち上げ可能な非公開変位の群層）と定め、誘導される有効全射 $`\pi_H: \mathscr{K}_\ell \twoheadrightarrow \mathscr{H}_\ell^{\mathrm{loc}}`$ の基点 $`1`$ 上のファイバー（ホモトピーファイバーとも一致する 0-切断群層）として **出力・変位保存核**

```math
\mathscr{N}_\ell \;:=\; \mathrm{hofib}_1\bigl(\pi_H: \mathscr{K}_\ell \twoheadrightarrow \mathscr{H}_\ell^{\mathrm{loc}}\bigr) \;\in\; \mathrm{Grp}(\mathrm{Disc}(\mathcal{X}))
```

（公開出力も非公開変位もともに不変に保つ変換の核）を定義する。

**定理4.3（Giraud–Lurie 非可換完全列・標数 $`2`$ の有限エタール閾値分散・統計的に独立な原因特定）.**
設定4.3aの下で、次が成り立つ。

1. **（Giraud–Lurie 非可換コホモロジー完全列と大域持ち上げ障害）** 分類スタック関手 $`B: \mathrm{Grp}(\mathcal{X}) \xrightarrow{\sim} \mathcal{X}_*^{\ge 1}`$ と非可換 1 次コホモロジー基点付き集合 $`H^1_\infty(\mathcal{X}; \mathscr{A}) := \pi_0 \Gamma(\mathcal{X}, B\mathscr{A})`$（$`\mathscr{A}`$-torsor の同値類集合）に対し、群と基点付き集合の完全列
   ```math
   1 \longrightarrow \Gamma(\mathcal{X}, \mathscr{N}_\ell) \longrightarrow \Gamma(\mathcal{X}, \mathscr{K}_\ell) \xrightarrow{\;\Gamma(\pi_H)\;} \Gamma(\mathcal{X}, \mathscr{H}_\ell^{\mathrm{loc}}) \xrightarrow{\;\partial_{\mathrm{leak}}\;} H^1_\infty(\mathcal{X}; \mathscr{N}_\ell) \longrightarrow H^1_\infty(\mathcal{X}; \mathscr{K}_\ell)
   ```
   が成立する（なお一般の高次群スタック $`\mathscr{K}_\ell, \mathscr{H}_\ell^{\mathrm{loc}} \in \mathrm{Grp}(\mathcal{X})`$ に対しては、各 $`\Gamma(\mathcal{X}, -)`$ を $`\pi_0\Gamma(\mathcal{X}, -)`$ に置き換え左側に $`\pi_1\Gamma(\mathcal{X}, \mathscr{H}_\ell^{\mathrm{loc}}) \to \pi_0\Gamma(\mathcal{X}, \mathscr{N}_\ell)`$ を補った長完全列が成立し、以下の持ち上げ障害の特徴づけは $`h \in \pi_0\Gamma(\mathcal{X}, \mathscr{H}_\ell^{\mathrm{loc}})`$ に対して同様に成り立つ）。特に、各開領域単体で出力不変な変換へ持ち上がる大域変位 $`h \in \Gamma(\mathcal{X}, \mathscr{H}_\ell^{\mathrm{loc}})`$ が全領域の集約観測のもとで大域出力不変な持ち上げを持たない（すなわち集約観測から $`h`$ の変化が識別される）ための**必要十分条件**は、接続写像による $`\mathscr{N}_\ell`$-torsor 類が非自明となること：
   ```math
   \partial_{\mathrm{leak}}(h) \;\neq\; * \;\in\; H^1_\infty(\mathcal{X};\, \mathscr{N}_\ell)
   ```
   である。
2. **（標数 $`2`$ の Zariski 位相における Vandermonde 不可能性と有限エタール閾値降下）**
   - **(2a) Zariski 位相における不可能性**：$`B = \mathrm{Spec}\,\mathbb{F}_2`$ 上では、整数 $`m \ge 3,\ 2 \le t \le m - 1`$ に対し、任意の Zariski 開被覆上で定義された $`\mathbb{F}_2`$ 上の 1 次元線形 $`(t, m)`$-閾値秘密分散（任意の $`t`$ 個のシェアから $`a_0 \in \mathbb{F}_2`$ を線形復元し、任意の $`t-1`$ 個のシェアが $`a_0`$ と独立な等濃度 torsor をなす構成）は存在しない（なお端点 $`t = m`$ に限り加法分散 $`s_m = a_0 + \sum_{i=1}^{m-1} s_i`$ が存在する）。
   - **(2b) 有限エタール被覆上の Weil 制限とガロア降下**：$`2^d > m`$（$`d \ge \lfloor \log_2 m \rfloor + 1`$）を満たすガロア拡大が定める**有限エタール全射被覆** $`p_{\text{ét}}: B' = \mathrm{Spec}\,\mathbb{F}_{2^d} \to B = \mathrm{Spec}\,\mathbb{F}_2`$（$`\Gamma = \mathrm{Gal}(\mathbb{F}_{2^d}/\mathbb{F}_2) \cong \mathbb{Z}/d\mathbb{Z}`$）上では、相異なる $`m`$ 個の非零元 $`\alpha_1, \dots, \alpha_m \in \mathbb{F}_{2^d}^\times`$ による評価射がすべての $`t`$-部分集合上で可逆な Vandermonde 行列式を持ち、Weil 制限 $`\Pi_{B'/B}\mathbb{G}_a \cong \mathbb{G}_{a, \mathbb{F}_2}^d`$ により $`\mathbb{F}_{2^d}`$ の固定 $`\mathbb{F}_2`$-基底に関する乗算作用素 $`\alpha_i`$ の正則表現行列 $`M_i \in \mathrm{GL}_d(\mathbb{F}_2)`$（$`i \neq i' \implies M_{i'} - M_i \in \mathrm{GL}_d(\mathbb{F}_2)`$）を用いた $`B`$ 上の $`d`$ ビットブロック $`(t, m)`$-閾値分散を与える。
     さらに $`m`$ が $`\mathbb{F}_{2^d}^\times`$ の相異なる $`\Gamma`$-軌道長の和で表せる $`d`$（とりわけ正規基底定理により常に長さ $`m`$ の単一 Frobenius 軌道 $`\{\alpha, \alpha^2, \dots, \alpha^{2^{m-1}}\} \subset \mathbb{F}_{2^m}^\times`$ が存在する $`d = m`$）を選べば、$`\Gamma`$-不変評価軌道のガロアエタールねじれ降下（分類類 $`\xi \in H^1_{\text{ét}}(B, S_m)`$）として次数 $`m`$ の有限エタール $`B`$-スキーム上へ評価射自体が降下する。
3. **（等濃度 torsor ファイバーによる統計的に独立な原因特定と独立情報源の不可欠性）**
   - **(3a) 外部の非公開パラメータに対する相互情報量 $`0`$ ビットの原因特定**：原因候補の有限集合を $`\mathcal{C}`$、外部の非公開パラメータの有限集合を $`S_{\mathrm{ext}}`$、各 $`c \in \mathcal{C}`$ の偏差・マスク空間を有限集合 $`E_c`$ とする。許容状態空間 $`\Omega = \bigsqcup_{c \in \mathcal{C}} (S_{\mathrm{ext}} \times E_c)`$ 上のシンドローム写像 $`\mathrm{Synd}: \Omega \to \mathcal{Y}`$ が次の 2 条件を満たすとする：
     (i) **候補分離条件**：$`c \neq c' \implies \mathrm{Synd}(S_{\mathrm{ext}} \times E_c) \cap \mathrm{Synd}(S_{\mathrm{ext}} \times E_{c'}) = \varnothing`$；
     (ii) **等濃度 torsor ファイバー条件**：各 $`c \in \mathcal{C}`$ と $`y \in \mathcal{Y}_c := \mathrm{Synd}(S_{\mathrm{ext}} \times E_c)`$ と任意の $`s \in S_{\mathrm{ext}}`$ に対し、ファイバー $`\Omega_{c, s, y} := \{e \in E_c \mid \mathrm{Synd}(s, e) = y\}`$ の濃度 $`\lvert\Omega_{c, s, y}\rvert = \kappa(c, y) > 0`$ が $`s \in S_{\mathrm{ext}}`$ に無関係な定数（たとえば核群 $`N_c`$ の torsor）である。
     このとき $`(C = c, S_{\mathrm{ext}} = s)`$ の下で $`E_c`$ が一様分布に従う任意の事前分布 $`P(S_{\mathrm{ext}}, C)`$ に対し、$`\mathrm{Synd}`$ は原因 $`C`$ を確率 $`1`$ で一意に特定しつつ条件付き Shannon 相互情報量 $`I(S_{\mathrm{ext}}; \mathrm{Synd} \mid C) = 0`$ を満たし、さらに $`S_{\mathrm{ext}}`$ と $`C`$ が確率論的に独立ならば無条件の相互情報量も厳密に $`I(S_{\mathrm{ext}}; \mathrm{Synd}) = 0`$（$`0`$ ビット）となる。
   - **(3b) 相関クラスタと基準情報源の同点および独立情報源による分離**：単一の基準情報源 $`s_0`$（重み $`w(s_0) = 1`$）と、内部で互いに無矛盾な $`c`$ 個（$`c \ge 1`$）の相関情報源クラスタ $`C_{\mathrm{corr}} = \{s_1, \dots, s_c\}`$（相関割引重み $`w(s_i) = 1/c`$）が対立して極小矛盾集合族 $`\mathcal{M}_0 = \{\{s_0, s_i\}\}_{i=1}^c`$ を形成するとき、最小重みヒット集合は $`H_1 = \{s_0\}`$ と $`H_2 = C_{\mathrm{corr}}`$ の 2 つであり、総重みは $`W(H_1) = 1 = \sum_{i=1}^c \frac{1}{c} = W(H_2)`$ となって任意の $`c \ge 1`$ で同点（識別不能）となる。
     一方、$`C_{\mathrm{corr}}`$ から独立な重み $`w(s^*) \ge 1/c`$ の情報源 $`s^*`$ が少なくとも 1 つ加わって $`s_0`$ と整合する（追加の極小矛盾集合 $`\{s^*, s_i\}_{i=1}^c`$ を生む）と、基準側の除外重みは $`W(\{s_0, s^*\}) = 1 + w(s^*) \ge 1 + 1/c`$ へ増加し、任意のクラスタ規模 $`c \ge 1`$ に対して厳密不等式
     ```math
     W(H_2) \;=\; \sum_{i=1}^c \frac{1}{c} \;=\; 1 \;<\; 1 + \frac{1}{c} \;\le\; W\bigl(\{s_0, s^*\}\bigr)
     ```
     により相関クラスタ $`H_2 = C_{\mathrm{corr}}`$ が一意な最小重みヒット集合として特定される。

**証明.**
**(1)** $`\pi_H: \mathscr{K}_\ell \twoheadrightarrow \mathscr{H}_\ell^{\mathrm{loc}}`$ は群対象の有効全射ゆえ、脱ループ同値 $`B: \mathrm{Grp}(\mathcal{X}) \xrightarrow{\sim} \mathcal{X}_*^{\ge 1}`$（Lurie *HTT* Lemma 7.2.2.11, Giraud Chap. III）によりホモトピーファイバー列 $`B\mathscr{N}_\ell \to B\mathscr{K}_\ell \xrightarrow{B\pi_H} B\mathscr{H}_\ell^{\mathrm{loc}}`$ を誘導する。極限を保存する基点付き大域切断 $`\Gamma(\mathcal{X}, -)`$ を施し、$`\Omega\Gamma(\mathcal{X}, B\mathscr{A}) \simeq \Gamma(\mathcal{X}, \mathscr{A})`$ を用いて長完全ホモトピー列の $`\pi_1`$ から $`\pi_0`$ までの部分を書き下せば主張の完全列を得る。完全性より $`\partial_{\mathrm{leak}}(h) = * \iff h \in \mathrm{im}\,\Gamma(\pi_H)`$ であり、対偶を取って $`\partial_{\mathrm{leak}}(h) \neq * \iff h \notin \mathrm{im}\,\Gamma(\pi_H)`$ が従う。

**(2)** 単一点既約 0 次元スキーム $`B = \mathrm{Spec}\,\mathbb{F}_2`$ 上の非空 Zariski 開被覆は剰余体を拡大できない。任意の有限次元 $`\mathbb{F}_2`$-状態空間上の線形 $`(t, m)`$-閾値方式（$`m \ge 3,\ 2 \le t \le m - 1`$）において、最初の $`t - 2`$ 個のシェア汎関数の共通核 $`V`$（1-秘匿性と 2-復元性より $`\dim_{\mathbb{F}_2} V \ge 2`$）へ制限すると、$`V`$ 上の $`(2, m')`$-閾値方式（$`m' := m - t + 2 \ge 3`$、秘密汎関数 $`\ell_0 \in V^\vee \setminus \{0\}`$ と残るシェア汎関数 $`\ell_1, \dots, \ell_{m'} \in V^\vee \setminus \{0\}`$）が誘導される。

1-秘匿性より各 $`1 \le i \le m'`$ で $`\ell_0 \notin \{0, \ell_i\}`$（特に $`\ell_i \neq \ell_0`$）、2-復元性より任意の $`1 \le i < j \le m'`$ で $`\ell_0 \in \mathrm{span}_{\mathbb{F}_2}(\ell_i, \ell_j) = \{0, \ell_i, \ell_j, \ell_i + \ell_j\}`$ となるため、すべての対 $`i < j`$ で $`\ell_i + \ell_j = \ell_0`$ が強制される。ところが $`m' \ge 3`$ では $`\ell_2 = \ell_0 + \ell_1 = \ell_3`$ から $`\ell_0 = \ell_2 + \ell_3 = 0`$ となり矛盾する。

一方、$`2^d > m`$ では有限次分離拡大 $`\mathbb{F}_{2^d}/\mathbb{F}_2`$ が定める有限エタール全射ガロア被覆 $`p_{\text{ét}}: B' \to B`$ 上で $`\lvert\mathbb{F}_{2^d}^\times\rvert = 2^d - 1 \ge m`$ 個の相異なる非零元 $`\alpha_1, \dots, \alpha_m`$ を取れる。任意の $`t`$-部分集合上で Vandermonde 行列式 $`\prod_{i < i'}(\alpha_{i'} - \alpha_i) \in \mathbb{F}_{2^d}^\times`$ は可逆であり、任意の $`(t-1)`$-部分集合上で $`a_0`$ を固定したシフト Vandermonde 行列式 $`(\prod_i \alpha_i)\prod_{i < i'}(\alpha_{i'} - \alpha_i) \in \mathbb{F}_{2^d}^\times`$ も可逆ゆえ、各 $`a_0`$ 上のファイバーは濃度一定の torsor をなす。

Weil 制限 $`\Pi_{B'/B}`$ により固定 $`\mathbb{F}_2`$-基底上の乗算作用素 $`\alpha_i`$ は正則表現行列 $`M_i \in \mathrm{GL}_d(\mathbb{F}_2)`$（$`M_{i'} - M_i \in \mathrm{GL}_d(\mathbb{F}_2)`$）へ移る。さらに $`m`$ が $`\mathbb{F}_{2^d}^\times`$ の相異なる $`\Gamma`$-軌道長の和で表せる $`d`$（特に正規基底定理により $`\mathbb{F}_2`$-線形独立な単一軌道 $`\{\alpha^{2^j}\}_{j=0}^{m-1} \subset \mathbb{F}_{2^m}^\times`$ が常に取れる $`d = m`$）では、$`\Gamma`$-不変評価集合 $`\{\alpha_1, \dots, \alpha_m\}`$ が次数 $`m`$ の有限エタール $`B`$-スキーム $`Z \to B`$ を定め、評価射自体がガロアエタール降下する。

**(3a)** 条件 (i) より像 $`\mathcal{Y} = \bigsqcup_{c \in \mathcal{C}} \mathcal{Y}_c`$ から $`c`$ が確率 $`1`$ で一意特定される。条件 (ii) と一様性から、任意の $`c \in \mathcal{C}, s \in S_{\mathrm{ext}}, y \in \mathcal{Y}_c`$ に対し $`P(\mathrm{Synd} = y \mid C = c, S_{\mathrm{ext}} = s) = \lvert\Omega_{c, s, y}\rvert / \lvert E_c\rvert = \kappa(c, y) / \lvert E_c\rvert`$ は $`s`$ に一切依存せず、$`I(S_{\mathrm{ext}}; \mathrm{Synd} \mid C) = 0`$ を得る。さらに $`S_{\mathrm{ext}}`$ と $`C`$ が独立ならば $`P(\mathrm{Synd} = y \mid S_{\mathrm{ext}} = s) = \frac{\kappa(c, y)}{\lvert E_c\rvert} P(C = c) = P(\mathrm{Synd} = y)`$ となり、対数尤度比が全点で $`\log_2 1 = 0`$ となって $`I(S_{\mathrm{ext}}; \mathrm{Synd}) = 0`$ が従う。

**(3b)** $`\mathcal{M}_0`$ のヒット集合 $`H`$ で $`s_0 \notin H`$ ならば全 $`s_i \in H`$ が必須ゆえ、極小ヒット集合は $`H_1 = \{s_0\}`$ と $`H_2 = C_{\mathrm{corr}}`$ のみでともに重み $`1`$ である。$`s^*`$ 追加後の $`\mathcal{M}_1 = \mathcal{M}_0 \cup \{\{s^*, s_i\}\}_{i=1}^c`$ では、$`H_2`$ は全 $`2c`$ 超辺を横断して重み $`1`$ を保つ一方、ある $`s_{i_0} \notin H`$ なる任意のヒット集合 $`H`$ は $`\{s_0, s^*\} \subseteq H`$ を強いられ $`W(H) \ge 1 + 1/c > 1 = W(H_2)`$ となる。□

**例4.3c（$`\mathbb{F}_2`$ ワンタイムパッド $`o_1 = r,\ o_2 = h \oplus r`$ における $`\check{H}^1(\mathscr{K}_\ell) = 0`$ の消滅と $`\partial_{\mathrm{leak}}(1) = [1] \neq 0`$）.**
状態空間 $`(h, r) \in \mathbb{F}_2^2`$ と 3 点 Alexandrov 空間 $`X = U_1 \cup U_2`$（$`U_1 = \{u_1, u_{12}\},\ U_2 = \{u_2, u_{12}\},\ U_{12} = \{u_{12}\}`$）上で、$`U_1`$ が $`o_1 = r`$ を、$`U_2`$ が $`o_2 = h \oplus r`$ を公開し、共有内部点 $`U_{12}`$ は直接の公開出力を持たないとする（0-切断アーベル群層としての $`\mathscr{K}_\ell, \mathscr{H}_\ell^{\mathrm{loc}}, \mathscr{N}_\ell`$ を計算する）。
1. **出力保存層 $`\mathscr{K}_\ell`$ 単体での消滅**：$`\mathscr{K}_\ell(U_1) = \{(a, 0)\} \cong \mathbb{F}_2`$, $`\mathscr{K}_\ell(U_2) = \{(b, b)\} \cong \mathbb{F}_2`$, $`\mathscr{K}_\ell(U_{12}) = \mathbb{F}_2^2`$ であり、Čech 0 次微分 $`d^0_{\mathscr{K}}((a, 0), (b, b)) = (a \oplus b, b)`$ は行列式 $`1 \in \mathbb{F}_2^\times`$ の**線形同型**となるため、出力保存層自体のコホモロジーは $`\check{H}^1(\mathcal{U}; \mathscr{K}_\ell) = \mathrm{coker}\,d^0_{\mathscr{K}} = 0`$ となる。
2. **出力・変位保存核 $`\mathscr{N}_\ell`$ による捕捉**：射影 $`\pi_H(\delta h, \delta r) = \delta h`$ は各開集合上で全射ゆえ $`\mathscr{H}_\ell^{\mathrm{loc}} = \underline{\mathbb{F}_2}`$、その核層 $`\mathscr{N}_\ell = \ker\pi_H`$ は $`\mathscr{N}_\ell(U_1) = \mathscr{N}_\ell(U_2) = 0`$, $`\mathscr{N}_\ell(U_{12}) = \{(0, \delta r)\} \cong \mathbb{F}_2`$ となって $`\check{H}^1(\mathcal{U}; \mathscr{N}_\ell) \cong \mathbb{F}_2`$ を持つ。変位 $`h = 1`$ の局所持ち上げ $`k_1 = (1, 0),\ k_2 = (1, 1)`$ の差から $`\partial_{\mathrm{leak}}(1) = [k_2|_{U_{12}} - k_1|_{U_{12}}] = [(0, 1)] = [1] \neq 0 \in \mathbb{F}_2`$ が得られ、$`o_1 \oplus o_2 = h`$ の集約関係を過不足なく捕捉する。

---

### 4.4 PTVV $`(-1)`$-シフト・シンプレクティック導来臨界軌跡・除算を含まない Hasse–Schmidt 二次形式 $`Q_\omega`$・冗長制約系の代表的な 4 類型の特徴づけ

**設定4.4a（普遍ラグランジュ関数の導来臨界軌跡と除算を含まない Hasse–Schmidt 二次形式 $`Q_\omega`$）.**
任意の可換基礎環 $`R`$（$`R = \mathbb{Z}, \mathbb{F}_2`$ を含む）上で、滑らかな要求パラメータ空間 $`\mathcal{T} = \mathrm{Spec}\,R[t_1, \dots, t_d]`$ と状態空間 $`\mathbb{A}^N_R = \mathrm{Spec}\,R[z_1, \dots, z_N]`$ 上の多項式 Law 系 $`F(t, z) = (f_1(t, z), \dots, f_m(t, z))^\top \in R[t, z]^m`$ を与える。固定要求点 $`t_0 \in R^d`$ における導来零点軌跡を $`\mathbb{R}Z(F_{t_0}) := \mathbf{Spec}\,A^{\mathrm{der}}_{t_0}`$（$`A^{\mathrm{der}}_{t_0} = R[z] \otimes^{\mathbf{L}}_{R[y_1,\dots,y_m]} R \in \mathrm{Ani}(\mathrm{CAlg}_R)`$）と書き、ラグランジュ乗数空間 $`M_{\mathrm{mult}} := \mathrm{Spec}\,R[z_1,\dots,z_N, \lambda_1,\dots,\lambda_m]`$ 上の**普遍ラグランジュ関数** $`\mathcal{W}_{t_0}(z, \lambda) := \langle \lambda, F(t_0, z) \rangle = \sum_{i=1}^m \lambda_i f_i(t_0, z)`$ の**導来臨界軌跡**をホモトピーファイバー積

```math
\mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}_{t_0}) \;:=\; M_{\mathrm{mult}} \;\times^h_{T^* M_{\mathrm{mult}}}\; M_{\mathrm{mult}}
```

（グラフ切断 $`d\mathcal{W}_{t_0}`$ と零切断の導来交差；Pantev–Toën–Vaquié–Vezzosi 2013）として構成する。多項式環 $`R[t, z]`$ 上の相対ヤコビ行列を $`\mathcal{J}_z := \frac{\partial F}{\partial z}(t, z) \in R[t, z]^{m \times N}`$ と記し、充足点 $`(t_0, z_0)`$（$`F(t_0, z_0) = 0`$）における点評価行列を $`J_z := \mathcal{J}_z(t_0, z_0)`$, $`J_t := \frac{\partial F}{\partial t}(t_0, z_0)`$, **ヤコビ余核の双対空間**を $`\Omega := \ker(J_z^\top) \cong H^1(\mathbb{T}_{\mathbb{R}Z(F_{t_0}), z_0})^\vee`$ と置く。切断冪零環 $`R[\varepsilon]/(\varepsilon^3)`$ 上の除算を含まない Hasse–Schmidt 展開

```math
F(t_0,\, z_0 + \varepsilon u) \;=\; F(t_0, z_0) \;+\; \varepsilon\, J_z u \;+\; \varepsilon^2\, F^{(2)}(t_0, z_0; u) \;\in\; \bigl(R[\varepsilon]/(\varepsilon^3)\bigr)^m
```

によって斉次 2 次多項式写像 $`F^{(2)}(t_0, z_0; -): R^N \to R^m`$ を抽出し、各 $`\omega \in \Omega`$ に対する **2 次障害形式**を $`Q_\omega(u) := \langle \omega, F^{(2)}(t_0, z_0; u) \rangle \in R`$ と定義する（構造力学においては、$`\Omega`$ は自己応力空間に、$`Q_\omega`$ は Connelly のプレストレス二次形式に対応する）。

**定理4.4（PTVV $`(-1)`$-シフト・シンプレクティック自己双対・Hasse–Schmidt 二次形式・冗長制約系の代表的な 4 類型の特徴づけ）.**
設定4.4aの下で、任意の可換環 $`R`$（および体 $`k`$ 上の評価点 $`(t_0, z_0)`$）について次が成り立つ。

1. **（$`(-1)`$-シフト余接同値と自己双対ブロック微分）** 任意の可換環 $`R`$ 上で標準導来スキーム同値
   ```math
   \mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}_{t_0}) \;\xrightarrow{\;\sim\;}\; T^*[-1]\mathbb{R}Z(F_{t_0}) \;:=\; \mathbf{Spec}\,\mathrm{LSym}_{A^{\mathrm{der}}_{t_0}}\!\bigl(\mathbb{T}_{\mathbb{R}Z(F_{t_0})/R}[1]\bigr)
   ```
   が成立し、臨界点 $`p = (z_0, \omega)`$（$`F(t_0, z_0) = 0,\ J_z^\top \omega = 0`$）における $`(-1)`$-シフト・シンプレクティック接複体 $`\mathbb{T}_{\mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}_{t_0}), p} \simeq \mathbb{L}_{\mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}_{t_0}), p}[-1]`$（次数 $`[0, 1]`$）の微分は対称ブロック行列
   ```math
   D_{\mathrm{PTVV}}(z_0, \omega) \;=\; \begin{pmatrix} \mathbf{H}_\omega(z_0) & J_z^\top \\ J_z & 0 \end{pmatrix}, \qquad \bigl(\mathbf{H}_\omega(z_0)\bigr)_{jl} := \sum_{i=1}^m \omega_i \frac{\partial^2 f_i}{\partial z_j \partial z_l}(t_0, z_0)
   ```
   で与えられる。
2. **（全標数で非退化性を保つ二次精錬としての $`Q_\omega`$）** $`Q_\omega: R^N \to R`$ は任意の $`a \in R,\ u, v \in R^N`$ に対して $`Q_\omega(a u) = a^2 Q_\omega(u)`$ および極化恒等式（付随する対称双線形形式 $`B_\omega`$）
   ```math
   B_\omega(u, v) \;:=\; Q_\omega(u + v) - Q_\omega(u) - Q_\omega(v) \;=\; u^\top \mathbf{H}_\omega(z_0)\, v \qquad \bigl(\text{特に } u^\top \mathbf{H}_\omega(z_0) u = 2 Q_\omega(u)\bigr)
   ```
   を満たす、除算を含まない $`\mathbf{H}_\omega(z_0)`$ の二次精錬である。標数 $`2`$（$`2 = 0 \in R`$）では対角二乗項に対して $`\mathbf{H}_\omega(z_0)`$ の対角成分が恒等消滅し $`u^\top \mathbf{H}_\omega(z_0) u \equiv 0`$ となるのに対し、$`Q_\omega(u)`$ は非零の 2 次障害を無損失で保持する。
3. **（冗長制約系 $`s_{\mathrm{gen}} > 0`$ における代表的な 4 類型の特徴づけと追加関係式による可解要求空間の次元公式）** 体 $`k`$（標数不問）上の古典充足スキーム $`\mathrm{Spec}(k[t, z]/(F))`$ の既約成分に被約誘導閉部分スキーム構造を入れた整域スキーム $`(\mathcal{M}_0)_{\mathrm{red}} = \mathrm{Spec}(k[t, z]/\mathfrak{p}_{\mathrm{gen}})`$（生成点 $`\eta_{\mathrm{gen}}`$ における余核次元 $`s_{\mathrm{gen}} := m - \mathrm{rank}_{\kappa(\eta_{\mathrm{gen}})}\mathcal{J}_z(\eta_{\mathrm{gen}}) > 0`$, したがって整域座標環上で $`\mathrm{Fitt}_{s_{\mathrm{gen}}-1}(\mathrm{coker}\,\mathcal{J}_z)|_{(\mathcal{M}_0)_{\mathrm{red}}} = 0`$）を取る。点 $`(t_0, z_0) \in (\mathcal{M}_0)_{\mathrm{red}}(k)`$（点別余核次元 $`s(t_0, z_0) := \dim_k \mathrm{coker}\,J_z \ge s_{\mathrm{gen}}`$）と許容要求接空間 $`\mathcal{D}_{\mathrm{req}} \subseteq T_{t_0}\mathcal{T}`$ に対し、次の代表的な 4 つの局所変形類型および次元低下公式が成立する：
   - **(I) 要求変形に対する形式的滑らかさとファイバー方向の 2 次孤立性**：
     - *(Ia) 横断スライスに沿う全次数の Hensel 持ち上げ*：局所自由 Fitting 条件 $`\mathrm{Fitt}_{s_{\mathrm{gen}}}(\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}})_{(t_0, z_0)} = (1)`$（すなわち $`s(t_0, z_0) = s_{\mathrm{gen}}`$）が成り立ち、独立な $`m - s_{\mathrm{gen}}`$ 本の基底式 $`F_{\mathrm{ind}}`$ と残る $`s_{\mathrm{gen}}`$ 本の従属式 $`F_{\mathrm{dep}}`$ に対し、$`z_0`$ を通り $`\ker J_z`$ に横断的な次元 $`m - s_{\mathrm{gen}}`$ の滑らかな閉部分スキーム $`\Sigma \subseteq \mathbb{A}^N_k`$（$`T_{z_0}\Sigma \oplus \ker J_z = k^N`$；例：非ピボット変数を $`z_{\mathrm{free}} = z_{\mathrm{free},0}`$ に固定した横断スライス）が存在するとする。
       さらに許容要求部分スキーム $`\mathcal{T}_{\mathrm{req}} \subseteq \mathcal{T}`$（$`T_{t_0}\mathcal{T}_{\mathrm{req}} = \mathcal{D}_{\mathrm{req}}`$）との直積上で制限イデアル所属 $`F_{\mathrm{dep}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma} \in (F_{\mathrm{ind}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma})\cdot \mathcal{O}_{\mathcal{T}_{\mathrm{req}}\times\Sigma, (t_0, z_0)}`$（特に 1 次直交条件 $`J_t(\mathcal{D}_{\mathrm{req}}) \subseteq \Omega^\perp = \mathrm{im}\,J_z`$ が従う）を満たすならば、任意の形式要求変形 $`t(\eta) \in \mathcal{T}_{\mathrm{req}}(k[[\eta]])`$（$`t(0) = t_0`$）は全次数 $`\nu \ge 1`$ にわたり障害ゼロで一意の形式冪級数解 $`z(\eta) \in \Sigma(k[[\eta]]) \subseteq k[[\eta]]^N`$（$`z(0) = z_0`$）へ Hensel 持ち上げ可能である。
     - *(Ib) 次数 $`\nu = 2`$ でのファイバー変位の阻止*：同時に $`\ker J_z \neq \{0\}`$ であり、族 $`\{Q_\omega\}_{\omega \in \Omega}`$ がファイバー接空間 $`\ker J_z`$ 上で**共通の非零等方ベクトルを持たない**（すなわち $`\forall u \in \ker J_z \setminus \{0\},\ \exists \omega \in \Omega,\ Q_\omega(u) \neq 0`$）ならば、要求固定 $`t = t_0`$ 下の任意の非零 1 次接ベクトル $`u \in \ker J_z \setminus \{0\}`$ は 2 次 Artin 環 $`k[\varepsilon]/(\varepsilon^3)`$ への持ち上げにおいて次数 **$`\nu = 2`$** で不能となる。
   - **(II) 高次障害が消滅する滑らかなファイバー変形**：$`\mathrm{Fitt}_{s_{\mathrm{gen}}}(\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}})_{(t_0, z_0)} = (1)`$ のもとで、横断スライス上にとどまらず全状態空間 $`\mathbb{A}^N_k`$ の要求固定ファイバー上で従属式が独立基底式の局所イデアル $`F_{\mathrm{dep}}(t_0, z) \in (F_{\mathrm{ind}}(t_0, z))\cdot \mathcal{O}_{\mathbb{A}^N_k, z_0}`$ に属する（したがって $`Q_\omega|_{\ker J_z} \equiv 0`$ を含む全次数 $`\nu \ge 2`$ のファイバー方向 Hasse–Schmidt 障害が恒等消滅する）領域では、ファイバー零点軌跡 $`Z(F(t_0, -))`$ は $`z_0`$ の近傍で次元 $`m_{\mathrm{fib}} = (N - m) + s_{\mathrm{gen}}`$ の滑らかなスキームとなる。
   - **(III) 1 次持ち上げ障害と追加関係式による可解要求空間の次元低下**：$`J_t(\mathcal{D}_{\mathrm{req}}) \not\subseteq \Omega^\perp`$ となる要求方向 $`\tau`$ は 1 次方程式 $`J_z \dot{z} + J_t \tau = 0`$ が解を持たず次数 **$`\nu = 1`$** で不能となる。さらに基準系 $`F_0(t, z) = 0`$（許容 1 次要求空間 $`\mathcal{E}_0 := \{\tau \in \mathcal{D}_{\mathrm{req}} \mid J_{t,0}\tau \in \mathrm{im}\,J_{z,0}\}`$, $`d_0 := \dim_k \mathcal{E}_0`$）に対し、点 $`(t_0, z_0)`$ で状態勾配が既知行空間に属する $`k`$ 本の関係式 $`g_r(t, z) = 0`$（$`d_z g_r = c_r^\top J_{z,0}`$）を追加した拡大系 $`\widetilde{F} = (F_0, g_1, \dots, g_k)^\top = 0`$ では、各線形汎関数 $`(d_t g_r - c_r^\top J_{t,0})|_{\mathcal{E}_0} \in \mathcal{E}_0^\vee`$ は $`c_r`$ の選択によらず一意に定まり、拡大後の可解 1 次要求次元 $`d_{\mathrm{eff}} := \dim_k \mathcal{E}_k`$ は厳密公式
     ```math
     d_{\mathrm{eff}} \;=\; d_0 - \mathrm{rank}\!\Bigl(\bigl(d_t g_r - c_r^\top J_{t,0}\bigr)_{r=1}^k \Big|_{\mathcal{E}_0}\Bigr)
     ```
     に従って低下する（特に要求 $`t`$ を参照しない定数固定式 $`d_t g_r = 0`$ では階数が $`d_0`$ に達した時点で $`d_{\mathrm{eff}} = 0`$ となる）。
   - **(IV) ヤコビ行列の階数低下（Fitting 退化軌跡）**：$`\mathrm{Fitt}_{s_{\mathrm{gen}}}(\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}})_{(t_0, z_0)} \neq (1)`$（すなわち $`\mathrm{rank}_k J_z < m - s_{\mathrm{gen}} \iff s(t_0, z_0) > s_{\mathrm{gen}}`$）となる特異軌跡では、被約成分上の余核加群 $`\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}}`$ が階数 $`s_{\mathrm{gen}}`$ の局所自由性を失い、ファイバー接空間の次元 $`(N - m) + s(t_0, z_0)`$ が生成点より真に増加する。
     なお $`\mathrm{Fitt}_{s_{\mathrm{gen}}} = (1)`$ のもとで $`Q_\omega|_{\ker J_z}`$ が非零かつ共通非零等方方向を持つ部分退化、$`Q_\omega|_{\ker J_z} \equiv 0`$ で次数 $`\nu \ge 3`$ のファイバー障害が残る第12章 例12.22、あるいは $`J_t(\mathcal{D}_{\mathrm{req}}) \subseteq \Omega^\perp`$ だがいかなる横断スライス $`\Sigma`$ 上でも $`F_{\mathrm{dep}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma} \notin (F_{\mathrm{ind}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma})`$ のため次数 $`\nu \ge 2`$ で要求障害が生じる中間領域は、上記各条件の成否によってこれら 4 類型から明確に区別される。

**証明.**
**(1)** 任意の可換環 $`R`$ 上で、導来対称代数関手 $`\mathrm{LSym}_{A^{\mathrm{der}}_{t_0}}: \mathrm{Mod}_{A^{\mathrm{der}}_{t_0}}^{\mathrm{cn}} \to \mathrm{Ani}(\mathrm{CAlg}_{A^{\mathrm{der}}_{t_0}})`$ は忘却関手の左随伴としてホモトピー余極限（余ファイバー）を保存する。

したがって 2 項自由複体 $`\mathbb{T}_{A^{\mathrm{der}}_{t_0}/R}[1] \simeq \mathrm{cofib}\bigl((A^{\mathrm{der}}_{t_0})^N \xrightarrow{\mathcal{J}_z} (A^{\mathrm{der}}_{t_0})^m\bigr)`$ は、$`1/r!`$ を一切用いることなく $`\mathrm{Ani}(\mathrm{CAlg}_R)`$ 内のホモトピー余引き戻し（導来テンソル積）$`A^{\mathrm{der}}_{t_0}[\lambda_1,\dots,\lambda_m] \otimes^{\mathbf{L}}_{A^{\mathrm{der}}_{t_0}[w_1,\dots,w_N]} A^{\mathrm{der}}_{t_0} \simeq R[z, \lambda] \otimes^{\mathbf{L}}_{R[y, w]} R`$（$`y_i \mapsto \partial_{\lambda_i}\mathcal{W}_{t_0} = f_i(t_0, z),\ w_j \mapsto \partial_{z_j}\mathcal{W}_{t_0} = \sum_{i=1}^m \lambda_i \partial_{z_j}f_i(t_0, z)`$）へ写り、$`\mathbb{R}\mathrm{Crit}_{\mathcal{L}}(\mathcal{W}_{t_0})`$ の定義式と標準同値になる。さらに臨界点 $`p = (z_0, \omega)`$ におけるこの導来テンソル積の余接・接複体の線形化が対称ブロック行列 $`D_{\mathrm{PTVV}}(z_0, \omega)`$ を与える。

**(2)** 多項式展開 $`F_i^{(2)}(t_0, z_0; u) = \sum_j c_{i, 2e_j} u_j^2 + \sum_{j < l} c_{i, e_j + e_l} u_j u_l`$ に対し、任意の可換環 $`R`$ 上で形式微分は $`\partial_{z_j}^2 f_i(t_0, z_0) = 2 c_{i, 2e_j}`$ および $`\partial_{z_j}\partial_{z_l} f_i(t_0, z_0) = c_{i, e_j + e_l}`$（$`j \neq l`$）を満たすため、$`Q_\omega(u+v) - Q_\omega(u) - Q_\omega(v) = u^\top \mathbf{H}_\omega(z_0) v`$ および $`2Q_\omega(u) = u^\top \mathbf{H}_\omega(z_0) u`$ が除算なしで成立する。

**(3)** (Ia) $`\mathrm{Fitt}_{s_{\mathrm{gen}}}(\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}})_{(t_0, z_0)} = (1)`$ と横断分解 $`T_{z_0}\Sigma \oplus \ker J_z = k^N`$（$`\ker J_z = \ker d_z F_{\mathrm{ind}}(t_0, z_0)`$）より、制限ヤコビ行列 $`J_{\mathrm{piv}} := d_z(F_{\mathrm{ind}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma})(t_0, z_0): T_{z_0}\Sigma \xrightarrow{\sim} k^{m - s_{\mathrm{gen}}}`$ は可逆であり、$`V(F_{\mathrm{ind}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma}) \to \mathcal{T}_{\mathrm{req}}`$ は $`(t_0, z_0)`$ でエタールである。

よって $`\Sigma`$ の局所座標に沿う逐次 Newton–Hensel 更新 $`\Delta_\nu := -J_{\mathrm{piv}}^{-1}\delta_\nu`$ により一意の形式冪級数解 $`z(\eta) \in \Sigma(k[[\eta]])`$ が定まり、$`\mathcal{O}_{\mathcal{T}_{\mathrm{req}}\times\Sigma, (t_0, z_0)}`$ 内の関係 $`F_{\mathrm{dep}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma} = C\cdot F_{\mathrm{ind}}|_{\mathcal{T}_{\mathrm{req}}\times\Sigma}`$ から $`F_{\mathrm{dep}}(t(\eta), z(\eta)) = 0`$ も全次数で自動充足される。

(Ib) $`k[\varepsilon]/(\varepsilon^3)`$ 上で $`F(t_0, z_0 + \varepsilon u + \varepsilon^2 w) = \varepsilon J_z u + \varepsilon^2(F^{(2)}(t_0, z_0; u) + J_z w) = 0`$ に $`\omega \in \ker J_z^\top`$ を左から掛ければ $`Q_\omega(u) = 0`$ が強制され、共通の非零等方ベクトルが存在しないことから $`u \neq 0`$ は次数 $`\nu = 2`$ で持ち上げ不能となる。(II) ではヤコビ判定法から $`Z(F_{\mathrm{ind}}(t_0, -))`$ が $`z_0`$ で次元 $`(N - m) + s_{\mathrm{gen}}`$ の滑らかなスキームであり、全状態空間上の局所イデアル等式 $`(F(t_0, z)) = (F_{\mathrm{ind}}(t_0, z))`$ から $`Z(F(t_0, -))`$ と局所同型になる。(IV) は整域スキーム $`(\mathcal{M}_0)_{\mathrm{red}}`$ 上で $`\mathrm{Fitt}_{s_{\mathrm{gen}}-1}(\mathrm{coker}\,\mathcal{J}_z|_{(\mathcal{M}_0)_{\mathrm{red}}}) = 0`$ が恒等成立することと、オイラー標数 $`\dim_k\ker J_z - \dim_k\mathrm{coker}\,J_z = N - m`$ および Fitting イデアルの局所自由判定（Eisenbud Prop. 20.8）による。

(III) 任意の $`c'_r - c_r \in \ker J_{z,0}^\top = \Omega_0`$ と $`\tau \in \mathcal{E}_0`$（$`J_{t,0}\tau \in \Omega_0^\perp`$）に対し $`(c'_r - c_r)^\top J_{t,0}\tau = 0`$ ゆえ $`\psi_r(\tau) := (d_t g_r - c_r^\top J_{t,0})\tau`$ は well-defined であり、$`J_{z,0}\dot{z} = -J_{t,0}\tau`$ を $`(d_z g_r)\dot{z} + (d_t g_r)\tau = 0`$ へ代入すれば $`\psi_r(\tau) = 0`$（$`1 \le r \le k`$）と厳密に同値となる。よって $`\mathcal{E}_k = \ker(\psi_1, \dots, \psi_k)|_{\mathcal{E}_0}`$ の次元定理から公式を得る。□

**反例4.4c（標数 $`2`$ における古典 PTVV Hessian $`\mathbf{H}_\omega = 0`$ の恒等消滅と $`Q_\omega \neq 0`$ による $`\nu = 2`$ 障害の検出・類型 (I) の具体実現）.**
$`R = k = \mathbb{F}_2`$ 上の原点 $`(t_0; z_0) = (0; 0, 0)`$ で $`F(t; z_1, z_2) = (z_1 - t,\, z_1 - t + z_2^2)^\top`$ を取ると、被約成分 $`(\mathcal{M}_0)_{\mathrm{red}} = V(z_1 - t, z_2) \cong \mathbb{A}^1_t`$ 上で $`s_{\mathrm{gen}} = s(0; 0, 0) = 1`$, $`J_z(0; 0, 0) = \begin{pmatrix}1 & 0 \\ 1 & 0\end{pmatrix}`$, $`\ker J_z = \mathbb{F}_2 \cdot u_0`$（$`u_0 = (0, 1)^\top`$）, $`\Omega = \mathbb{F}_2 \cdot \omega_0`$（$`\omega_0 = (1, 1)^\top`$）である。

横断スライス $`\Sigma = \{z_2 = 0\}`$ 上では $`F_{\mathrm{dep}}|_{\mathbb{A}^1_t \times \Sigma} = z_1 - t \in (z_1 - t)`$ が成り立って任意の要求変形 $`t(\eta)`$ が $`z(\eta) = (t(\eta), 0)`$ へ全次数で持ち上がる［(Ia) 成立］と同時に、$`\partial_{z_2}^2 f_2 = 2 = 0 \in \mathbb{F}_2`$ のため古典 PTVV Hessian は $`\mathbf{H}_{\omega_0} = \mathbf{0}_{2 \times 2}`$ へ恒等消滅するにもかかわらず、$`\mathbb{F}_2[\varepsilon]/(\varepsilon^3)`$ 上では $`F(0; \varepsilon u_0) = \varepsilon^2(0, 1)^\top`$ より $`Q_{\omega_0}(u_0) = 1 \neq 0 \in \mathbb{F}_2`$ となってファイバー方向 $`u_0`$ の $`\nu = 2`$ 持ち上げ不能性を無損失で検出する（(Ib) 成立；一般の標数でも $`\omega_0 = (-1, 1)^\top`$ で同様に成立する）。

---

### 4.5 余分な退化成分における古典 $`\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y))`$ の消滅と導来余接ファイバー・非全射層射の 2 段短完全列による 3 分類

**命題4.5（生成解軌跡外の余分な既約成分における古典 Kähler 微分 $`\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y))`$ の消滅）.**
任意の体 $`k`$ 上で要求基礎環を $`B = k[t]`$、状態環を $`A = k[t, z]/(tz)`$（単一 Law $`F(t, z) = tz = 0`$）とする。一般要求点 $`t \neq 0`$ 上の生成解軌跡 $`\mathcal{M}_{\mathrm{gen}} = \mathrm{Spec}\,A_t = V(z) \setminus V(t)`$ では相対ヤコビ行列 $`J_z = (t)`$ は可逆であり、生成点における余核次元は $`s_{\mathrm{gen}} = 0`$ である。しかるに、生成解軌跡の Zariski 閉包 $`\overline{\mathcal{M}_{\mathrm{gen}}} = V(z)`$ の外側に位置する**余分な既約成分（退化成分）$`V(t)`$ 上の点** $`y = (t = 0, z = 1) \in \mathrm{Spec}\,A`$（極大イデアル $`\mathfrak{m}_y = (t, z - 1)`$, 剰余体 $`\kappa(y) = A/\mathfrak{m}_y \cong k`$）では、相対ヤコビ行列が $`J_z(y) = (0)`$ へ階数低下（余核次元の増加 $`\Delta s_{\mathrm{deg}}(y) = 1 - 0 = 1 > 0`$）しているにもかかわらず、局所化した Kähler 微分加群 $`(\Omega^1_{A/B})_{\mathfrak{m}_y} \cong A_{\mathfrak{m}_y}\,dz`$ は階数 $`1`$ の自由 $`A_{\mathfrak{m}_y}`$-加群となり、すべての $`i \ge 1`$ に対して

```math
\mathrm{Tor}_i^A\bigl(\Omega^1_{A/B},\, \kappa(y)\bigr) \;=\; 0 \qquad \bigl(\text{特に }\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y)) = 0\bigr)
```

となる。

**証明.**
相対 Kähler 微分加群は余法表示により $`\Omega^1_{A/B} \cong A\,dz / (t\,dz)`$ である。極大イデアル $`\mathfrak{m}_y = (t, z - 1)`$ における局所環 $`A_y := A_{\mathfrak{m}_y}`$ では $`z \notin \mathfrak{m}_y`$ ゆえ $`z \in A_y^\times`$ は**単元**であり、$`A_y`$ 内の関係式 $`tz = 0`$ に $`z^{-1}`$ を掛ければ恒等的に $`t = 0 \in A_y`$ が成り立つ。したがって $`(\Omega^1_{A/B})_y \cong A_y\,dz / (0) = A_y\,dz`$ は階数 $`1`$ の自由 $`A_y`$-加群となり、局所化の平坦性から全 $`i \ge 1`$ で $`\mathrm{Tor}_i^A(\Omega^1_{A/B}, \kappa(y)) \cong \mathrm{Tor}_i^{A_y}(A_y\,dz, \kappa(y)) = 0`$ が従う。□

**定理4.6（導来余接引き戻しファイバー $`H^{-1}(\mathbf{L}\iota_y^* \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}})`$ によるヤコビ階数低下の無条件捕捉と非全射層射の 2 段短完全列による 3 分類）.**
1. **（導来余接ファイバーの無条件等式と 2 乗イデアル $`I_{\mathrm{deg}}^2`$ に属する退化の捕捉）** 整域基礎環上の要求空間 $`\mathcal{U} = \mathrm{Spec}\,B`$、多項式環 $`P_{\mathrm{rel}} = B[z_1, \dots, z_N]`$, および Law 系 $`F = (f_1, \dots, f_m)^\top \in P_{\mathrm{rel}}^m`$ が定める導来スキーム $`\mathbb{R}\mathcal{M} := \mathbb{R}Z(F) = \mathbf{Spec}(P_{\mathrm{rel}} \otimes^{\mathbf{L}}_{B[y_1,\dots,y_m]} B)`$ に対し、古典解スキーム $`\mathrm{Spec}(P_{\mathrm{rel}}/(F))`$ の基底 $`\mathcal{U}`$ 上支配的な既約成分（生成解軌跡）$`\mathcal{M}_{\mathrm{gen}}`$ の生成点 $`\eta_{\mathrm{gen}}`$ における余核次元を $`s_{\mathrm{gen}} := m - \mathrm{rank}\,J_z(\eta_{\mathrm{gen}})`$ とする。任意の古典点 $`\iota_y: \mathrm{Spec}\,\kappa(y) \hookrightarrow \mathbb{R}\mathcal{M}`$ において、導来相対余接複体の左導来引き戻しは無条件の厳密等式
   ```math
   \Delta s_{\mathrm{deg}}(y) \;:=\; \dim_{\kappa(y)} H^{-1}\bigl(\mathbf{L}\iota_y^* \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}\bigr) - s_{\mathrm{gen}} \;=\; \mathrm{rank}\,J_z(\eta_{\mathrm{gen}}) - \mathrm{rank}\,J_z(y)
   ```
   を満たす。特に：
   - **(1a)** 命題4.5の余分な既約成分上の点 $`y = (t=0, z=1)`$（$`tz`$ は $`B[z]`$ の非零因子ゆえ古典環の Quillen 余接複体自体が $`\mathbb{L}_{A/B} \simeq \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}`$ と擬同型）では $`\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y)) = 0`$ であるにもかかわらず $`\Delta s_{\mathrm{deg}}(y) = 1 > 0`$ を与える；
   - **(1b)** イデアル $`I_{\mathrm{deg}} \subseteq \mathfrak{m}_y`$ に対し $`f_{i_0} \in I_{\mathrm{deg}}^2`$（$`s_{\mathrm{gen}} = 0`$）となる 2 乗退化（1 変数ずつの摂動では $`f_{i_0} = 0`$ が恒等維持される点、例：$`f_1 = (t_1 - 1)z_1`$ の $`y = (1, 0)`$）でも Leibniz 則 $`\partial_{z_j} f_{i_0} \in I_{\mathrm{deg}} \subseteq \mathfrak{m}_y`$ により $`\Delta s_{\mathrm{deg}}(y) \ge 1 > 0`$ を与える；
   - **(1c)** 局所環 $`A_y`$（$`A = P_{\mathrm{rel}}/(F)`$）上で $`J_z^\top: A_y^m \to A_y^N`$ が単射（したがって $`s_{\mathrm{gen}} = 0`$）である相対完全交差の生成閉包点では古典量 $`\dim_{\kappa(y)}\mathrm{Tor}_1^A(\Omega^1_{A/B}, \kappa(y))`$ に一致する。
2. **（非全射層射 $`\tau_*: \mathcal{F}_t \to \mathcal{F}_{t+1}`$ の 2 段短完全列によるコホモロジー消滅の 3 分類）** site $`\mathcal{X}`$ 上のアーベル層（または層の複体）の射 $`\tau_*: \mathcal{F}_t \to \mathcal{F}_{t+1}`$ を、核層 $`\mathcal{K}^{\ker}_\tau := \ker(\tau_*)`$、層化像 $`\mathcal{I}_\tau := \mathrm{im}(\tau_*)`$、余核層 $`\mathcal{C}^{\mathrm{cok}}_\tau := \mathrm{coker}(\tau_*)`$ によって 2 本の短完全列
   ```math
   0 \longrightarrow \mathcal{K}^{\ker}_\tau \xrightarrow{\;\iota_{\ker}\;} \mathcal{F}_t \xrightarrow{\;p_{\mathrm{im}}\;} \mathcal{I}_\tau \longrightarrow 0, \qquad 0 \longrightarrow \mathcal{I}_\tau \xrightarrow{\;\iota_{\mathrm{im}}\;} \mathcal{F}_{t+1} \xrightarrow{\;p_{\mathrm{cok}}\;} \mathcal{C}^{\mathrm{cok}}_\tau \longrightarrow 0
   ```
   （$`\tau_* = \iota_{\mathrm{im}} \circ p_{\mathrm{im}}`$）へ標準分解する。変更前の非零障害類 $`[\omega_t] \neq 0 \in H^q(\mathcal{X}, \mathcal{F}_t)`$ と許可範囲内の補正類 $`[\Delta_{\mathrm{rep}}] \in H^q(\mathcal{X}, \mathcal{F}_t)`$ に対し、残差類 $`[\tilde{\omega}] := [\omega_t] - [\Delta_{\mathrm{rep}}] \in H^q(\mathcal{X}, \mathcal{F}_t)`$ が変更後の層上で消滅する（$`H^q(\tau_*)([\tilde{\omega}]) = 0 \in H^q(\mathcal{X}, \mathcal{F}_{t+1})`$）事象は、互いに排反かつ網羅的な次の **3 つのコホモロジー条件** に完全分類される：
   - **(I) 元の層における消滅**：$`[\tilde{\omega}] = 0 \in H^q(\mathcal{X}, \mathcal{F}_t)`$；
   - **(II) 核層からの像による消滅**：$`[\tilde{\omega}] \neq 0 \in H^q(\mathcal{X}, \mathcal{F}_t)`$ かつ $`H^q(p_{\mathrm{im}})([\tilde{\omega}]) = 0 \in H^q(\mathcal{X}, \mathcal{I}_\tau)`$。これは第 1 短完全列より $`[\tilde{\omega}] \in \mathrm{im}\bigl(H^q(\iota_{\ker}): H^q(\mathcal{X}, \mathcal{K}^{\ker}_\tau) \to H^q(\mathcal{X}, \mathcal{F}_t)\bigr) \setminus \{0\}`$ と必要十分同値である；
   - **(III) 余核層の連結準同型による消滅**：$`H^q(p_{\mathrm{im}})([\tilde{\omega}]) \neq 0 \in H^q(\mathcal{X}, \mathcal{I}_\tau)`$ かつ $`H^q(\tau_*)([\tilde{\omega}]) = 0 \in H^q(\mathcal{X}, \mathcal{F}_{t+1})`$。これは第 2 短完全列の連結準同型 $`\delta_{\mathrm{cok}}`$ により $`H^q(p_{\mathrm{im}})([\tilde{\omega}]) \in \mathrm{im}\bigl(\delta_{\mathrm{cok}}: H^{q-1}(\mathcal{X}, \mathcal{C}^{\mathrm{cok}}_\tau) \to H^q(\mathcal{X}, \mathcal{I}_\tau)\bigr) \setminus \{0\}`$ と必要十分同値である。

**証明.**
**(1)** ホモトピー余引き戻し（pushout）正方形 $`B[y_1,\dots,y_m] \to P_{\mathrm{rel}},\ B[y_1,\dots,y_m] \to B`$ に対する余接複体の基底変換・推移完全三角（Quillen–Illusie, Lurie *SAG* §25.3）より、$`\mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}} \simeq [\mathcal{O}_{\mathbb{R}\mathcal{M}}^m \xrightarrow{J_z^\top} \mathcal{O}_{\mathbb{R}\mathcal{M}}^N]`$（次数 $`[-1, 0]`$）は 2 項自由複体である。よって左導来引き戻しは項別テンソル積 $`\mathbf{L}\iota_y^* \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}} \simeq [\kappa(y)^m \xrightarrow{J_z(y)^\top} \kappa(y)^N]`$ で厳密に計算され、任意の点 $`y`$ で $`\dim_{\kappa(y)} H^{-1}(\mathbf{L}\iota_y^* \mathbb{L}_{\mathbb{R}\mathcal{M}/\mathcal{U}}) = \dim_{\kappa(y)}\ker(J_z(y)^\top) = m - \mathrm{rank}\,J_z(y)`$ が成り立つ。$`s_{\mathrm{gen}}`$ を引けば主張の等式を得、(1a)–(1c) も直ちに従う。

**(2)** $`H^q(\tau_*)([\tilde{\omega}]) = H^q(\iota_{\mathrm{im}})(H^q(p_{\mathrm{im}})([\tilde{\omega}])) = 0`$ のもとで、「$`[\tilde{\omega}] = 0`$」「$`[\tilde{\omega}] \neq 0 \land H^q(p_{\mathrm{im}})([\tilde{\omega}]) = 0`$」「$`H^q(p_{\mathrm{im}})([\tilde{\omega}]) \neq 0`$」の 3 条件は排反かつ網羅的であり、2 本の長完全列における完全性 $`\ker H^q(p_{\mathrm{im}}) = \mathrm{im}\,H^q(\iota_{\ker})`$ および $`\ker H^q(\iota_{\mathrm{im}}) = \mathrm{im}\,\delta_{\mathrm{cok}}`$ から (II)・(III) の特徴づけを得る。□

**例4.6a（$`q = 1`$ における余核層の連結準同型による相殺の有限層モデル）.**
円周の 2 開集合被覆 $`X = U_1 \cup U_2`$（$`U_{12} = V_+ \sqcup V_-`$ は非連結 2 点集合）上の定数層 $`\mathcal{F}_t = \underline{\mathbb{Z}}`$（$`\check{H}^1(X, \mathcal{F}_t) \cong \mathbb{Z}`$, 非零障害 $`[\omega_t] = [1] \neq 0`$）を考える。内部補正を一切行わず（$`\Delta_{\mathrm{rep}} = 0,\ \mathcal{K}^{\ker}_\tau = 0,\ \mathcal{I}_\tau = \underline{\mathbb{Z}}`$）、$`\check{H}^1(X, \mathcal{F}_{t+1}) = 0`$ となる軟弱拡張層 $`0 \to \underline{\mathbb{Z}} \xrightarrow{\iota_{\mathrm{im}}} \mathcal{F}_{t+1} \to \mathcal{C}^{\mathrm{cok}}_\tau \to 0`$ へ埋め込むとする。

このとき $`H^0(X, \mathcal{C}^{\mathrm{cok}}_\tau) \xrightarrow{\delta_{\mathrm{cok}}} H^1(X, \underline{\mathbb{Z}}) \to 0`$ が全射となり、非零の内部障害 $`H^1(p_{\mathrm{im}})([\omega_t]) = [1] \neq 0`$ が余核切断 $`c_{\mathrm{cok}} \in H^0(X, \mathcal{C}^{\mathrm{cok}}_\tau)`$ の連結準同型像 $`\delta_{\mathrm{cok}}(c_{\mathrm{cok}}) = [1]`$ によって $`\mathcal{F}_{t+1}`$ 上でゼロに相殺される。定理4.6(2) の条件 (III) はこの相殺を条件 (I)（元の層における消滅）から厳密に分離する。

---

## 5. 計算可能なドメイン特殊化と 5 段依存一般化代数理論 $`\mathbb{G}_{\mathrm{PCC}}`$

本節では、第2節〜第4節の一般理論が計算可能な有限代数・組合せ論へ厳密に還元される 3 つのドメイン特殊化と証明書理論を証明する。具体的には、5.1節で対数・モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上の座標閉部分スキーム・最小初期資源数 $`k^*`$・冪零元を保つ構文的有理 $`LDL^\top`$ SOS（問題24.8 後半の解決）を、5.2節で非可換道代数表現の King $`\theta`$-安定性・トロピカル残余化 Hankel 実現・アフィン変換列における $`m = n \implies 1 + \binom{n}{2}`$ の相転移定理を、5.3節で高次冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$, 2 プレイヤー交互ゲームの Weil 制限不動点 $`\mathcal{A}_{\min}`$, および 5 段依存一般化代数理論 $`\mathbb{G}_{\mathrm{PCC}}`$ の小カーネル検算健全性を確立する。

### 5.1 対数・モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ の座標閉部分スキームと最小初期資源数 $`k^*`$・冪零元を保つ構文的有理 $`LDL^\top`$ SOS（問題24.8 後半の解決）

**設定5.1a（対数・モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上の離散遷移系と座標閉部分スキーム）.**
標準自由可換モノイド $`\mathbb{N}^n`$ が定めるアフィン・モノイドスキーム $`X_{\mathrm{mon}} := \mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n] = \mathrm{Spec}\,\mathbb{Z}[x_1, \dots, x_n]`$ に Kato の細飽和対数構造 $`\alpha_{\mathrm{log}}: \mathbb{N}^n \to \mathbb{Z}[x_1,\dots,x_n]`$（$`e_i \mapsto x_i`$）を備え、任意の部分集合 $`\Sigma \subseteq \{1, \dots, n\}`$ に対し素単項式イデアル $`I_\Sigma := (x_i : i \in \Sigma)`$ が定義する閉部分スキーム $`Z_\Sigma := V(I_\Sigma) = \mathrm{Spec}(\mathbb{Z}[x_1,\dots,x_n]/I_\Sigma) \hookrightarrow X_{\mathrm{mon}}`$ を**座標閉部分スキーム**と呼ぶ。

$`n`$ 個の資源座標と $`m`$ 個の遷移規則 $`R_r: \sum_{i=1}^n \alpha_{r,i} X_i \to \sum_{i=1}^n \beta_{r,i} X_i`$（$`\mathrm{Pre} = (\alpha_{r,i}) \in \mathbb{N}^{m \times n},\ \mathrm{Post} = (\beta_{r,i}) \in \mathbb{N}^{m \times n}`$, 変化行列 $`S := \mathrm{Post} - \mathrm{Pre} \in \mathbb{Z}^{m \times n}`$）に対し、① **離散モノイド遷移**（$`m \ge \alpha_r`$ のとき $`m' = m - \alpha_r + \beta_r \in \mathbb{N}^n`$）と、② **単項式質量作用射** $`f_r: X_{\mathrm{mon}} \to X_{\mathrm{mon}}`$（$`f_r^*(x_i) := x_i + (\beta_{r,i} - \alpha_{r,i}) \prod_{j=1}^n x_j^{\alpha_{r,j}}`$）を定める。生成遷移集合 $`{}^\bullet\Sigma := \{r \mid \exists i \in \Sigma,\ \beta_{r,i} > 0\}`$ と消費遷移集合 $`\Sigma^\bullet := \{r \mid \exists j \in \Sigma,\ \alpha_{r,j} > 0\}`$ が $`{}^\bullet\Sigma \subseteq \Sigma^\bullet`$ を満たすとき、ペトリネットの標準用語に従い $`\Sigma`$ を**サイフォン**と呼ぶ。

**定理5.1b（サイフォンと順方向不変な座標閉部分スキームの全単射・Farkas バリア・有向順序制約下のカット幅 $`b_w^{\mathrm{dir}}(G, \preceq) = k^*`$）.**
設定5.1aの下で、次がすべて成り立つ。

1. **（サイフォンと順方向不変な座標閉部分スキームの全単射）** 任意の部分集合 $`\Sigma \subseteq \{1, \dots, n\}`$ について、次の 3 条件は互いに必要十分同値である：
   - (i) $`\Sigma`$ はサイフォン（$`{}^\bullet\Sigma \subseteq \Sigma^\bullet`$）である；
   - (ii) 離散零点集合 $`Z_\Sigma(\mathbb{N}) = \{m \in \mathbb{N}^n \mid \forall i \in \Sigma,\ m_i = 0\}`$ はすべての有効化可能な離散遷移の下で順方向不変である；
   - (iii) 座標閉部分スキーム $`Z_\Sigma = V(I_\Sigma) \subset \mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ はすべての質量作用射 $`f_1, \dots, f_m`$ の下でスキーム論的に順方向不変（全 $`r`$ で $`f_r^*(I_\Sigma) \subseteq I_\Sigma`$、したがって双対数環を含む任意の可換環値点上で不変）である。
2. **（Farkas 線形双対によるサイフォン閾値保護バリア）** サイフォン $`\Sigma \subseteq \{1, \dots, n\}`$ と正整数閾値 $`q \in \mathbb{Z}_{\ge 1}`$ に対し、線形関数 $`\Psi(x) = w^\top x`$（$`w \in \mathbb{Q}^n`$）と定数 $`\alpha_0 \in \mathbb{Q}_{>0}`$ が
   ```math
   S w \;\ge\; 0, \qquad w_i \;\le\; \alpha_0 \;\; (\forall i \in \Sigma), \qquad w_l \;\le\; 0 \;\; (\forall l \notin \Sigma), \qquad \Psi(x(0)) \;\ge\; \alpha_0 q
   ```
   を満たすならば、初期状態 $`x(0) \in \mathbb{N}^n`$ から任意の有限長遷移列で到達可能なすべての状態 $`x(t) \in \mathbb{N}^n`$ において $`\sum_{i \in \Sigma} x_i(t) \ge q > 0`$ が保たれ、座標閉部分スキーム $`Z_\Sigma`$ および閾値未満の領域 $`\{\sum_{i \in \Sigma} x_i < q\}`$ への到達が恒久的に防止される。さらに Farkas の補題により、上記の $`(w, \alpha_0)`$ が存在するための**必要十分条件**は、連続緩和された非負到達可能錐 $`\{x(0) + S^\top v \mid v \in \mathbb{Q}_{\ge 0}^m\} \cap \mathbb{Q}_{\ge 0}^n`$ 内に $`\sum_{i \in \Sigma} y_i < q`$ となる点 $`y`$ が存在しないことである。
3. **（有向順序制約下のカット幅と非負経路への持ち上げに必要な最小初期資源数 $`k^*`$ の一致）** 先行半順序 $`(V_{\mathrm{step}}, \preceq)`$ を持つ有限工程集合と、工程 $`s^-(e)`$ で一時資源 $`C`$（付録E 設定E.3；化学反応ネットワークにおける再生触媒に対応する）を 1 単位消費し厳密に後続する工程 $`s^+(e)`$（$`s^-(e) \prec s^+(e)`$）で 1 単位再生する有向多重グラフ $`G = (V_{\mathrm{step}}, E_{\mathrm{br}})`$ を考える（総収支は $`\Delta C = 0 \in \mathbb{Z}`$ ゆえローラン群スキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{Z}^n]`$ 上では初期資源数 $`0`$ から可解である）。
   幅 $`\le w`$ の許容順序イデアルの真昇鎖 $`\varnothing = M_0 \subsetneq M_1 \subsetneq \dots \subsetneq M_\ell = V_{\mathrm{step}}`$（$`1 \le \lvert M_t \setminus M_{t-1}\rvert \le w`$）と有向カット $`\partial^{\mathrm{dir}}_G(M) := \{e \in E_{\mathrm{br}} \mid s^-(e) \in M,\ s^+(e) \notin M\}`$ に基づき、**有向順序制約下のカット幅**を
   ```math
   b_w^{\mathrm{dir}}(G, \preceq) \;:=\; \min_{(M_0, \dots, M_\ell)} \;\max_{0 \le t \le \ell} \bigl\lvert\partial^{\mathrm{dir}}_G(M_t)\bigr\rvert
   ```
   と定義する。段単位の一括遷移意味論（付録E 設定E.3 と同様、同一段 $`M_t \setminus M_{t-1}`$ 内で消費・同時再生される内部一時資源は段の区切りに残らない設定；$`w = 1`$ では各工程 $`v`$ における同時再生 $`d^-(v)`$ と消費 $`d^+(v)`$ を相殺した純変化 $`\alpha_{v,C} = \max(0, d^+(v)-d^-(v)),\ \beta_{v,C} = \max(0, d^-(v)-d^+(v))`$ による設定5.1a の単一遷移列と一致）のもとで、$`\mathbb{Z}^n`$-経路を $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上の非負経路へ持ち上げるために必要な最小初期資源数 $`k^*`$ は厳密に $`k^* = b_w^{\mathrm{dir}}(G, \preceq)`$ に一致する。
   また正の線形保存則 $`c^\top x = M`$（$`c \in \mathbb{Z}_{\ge 1}^n,\ M \in \mathbb{N}`$）を持つ任意のモノイド遷移系では、非負格子条件 $`x \in \mathbb{N}^n`$ は $`M_i := \lfloor M/c_i \rfloor`$ とした **$`\mathrm{Spec}\,\mathbb{Z}`$ 上有限（相対次元 $`0`$；有理ファイバー上で $`0`$ 次元被約）な有界格子箱の閉部分スキーム**
   ```math
   \mathrm{Spec}\Bigl(\mathbb{Z}[x_1,\dots,x_n] \big/ \bigl(c^\top x - M,\ \textstyle\prod_{r=0}^{M_i}(x_i - r)\bigr)_{i=1}^n\Bigr)
   ```
   の $`\mathbb{Z}`$-点と厳密に同値になる。

**証明.**
**(1)** (i)$`\Rightarrow`$(ii)：$`m \in Z_\Sigma(\mathbb{N})`$ で $`R_r`$ が有効（$`m \ge \alpha_r`$）ならば $`r \notin \Sigma^\bullet`$ であり、$`{}^\bullet\Sigma \subseteq \Sigma^\bullet`$ より $`r \notin {}^\bullet\Sigma`$、すなわち全 $`i \in \Sigma`$ で $`\alpha_{r,i} = \beta_{r,i} = 0`$ ゆえ $`m'_i = 0`$ が保たれる。(ii)$`\Rightarrow`$(i)：$`r \in {}^\bullet\Sigma \setminus \Sigma^\bullet`$ があれば $`m|_\Sigma = 0,\ m|_{\Sigma^c} = \alpha_r|_{\Sigma^c}`$ で $`R_r`$ が有効化されて $`Z_\Sigma(\mathbb{N})`$ の外へ移る。

(i)$`\Leftrightarrow`$(iii)：$`f_r^*(I_\Sigma) \subseteq I_\Sigma \iff \forall i \in \Sigma,\ (\beta_{r,i} - \alpha_{r,i})\prod_{j=1}^n x_j^{\alpha_{r,j}} \in I_\Sigma`$ であり、$`r \in \Sigma^\bullet`$ では単項式積自体が $`I_\Sigma`$ に属し、$`r \notin \Sigma^\bullet`$ では素イデアル $`I_\Sigma`$ が $`\prod_{l \notin \Sigma} x_l^{\alpha_{r,l}}`$ を含まないため全 $`i \in \Sigma`$ で $`\beta_{r,i} = 0`$（$`r \notin {}^\bullet\Sigma`$）であることと同値になる。

**(2)** $`S w \ge 0`$ より $`\Psi(x(t)) \ge \Psi(x(0)) \ge \alpha_0 q`$ が帰納的に保たれ、$`x_j(t) \ge 0,\ w_i \le \alpha_0\ (i \in \Sigma),\ w_l \le 0\ (l \notin \Sigma)`$ から $`\alpha_0 \sum_{i \in \Sigma} x_i(t) \ge \Psi(x(t)) \ge \alpha_0 q`$ を得る。また主問題 $`\min\{\mathbf{1}_\Sigma^\top(x(0) + S^\top v) \mid v \ge 0,\ S^\top v \ge -x(0)\}`$（$`v = 0`$ で常に実行可能）の最小値が $`q`$ 以上であることは、有理線形計画強双対（Farkas の補題）により $`\lambda \in \mathbb{Q}_{\ge 0}^n`$ で $`S(\mathbf{1}_\Sigma - \lambda) \ge 0,\ (\mathbf{1}_\Sigma - \lambda)^\top x(0) \ge q`$ を満たすものの存在と同値であり、$`w := \alpha_0(\mathbf{1}_\Sigma - \lambda)`$ の変数変換で 4 不等式と一致する。

**(3)** $`s^-(e) \prec s^+(e)`$ かつ $`M_t`$ が順序イデアルであるから $`s^+(e) \in M_t \implies s^-(e) \in M_t`$ が成り立ち、時刻 $`t`$ までの純消費量は $`\lvert\{e \mid s^-(e) \in M_t\}\rvert - \lvert\{e \mid s^+(e) \in M_t\}\rvert = \lvert\partial^{\mathrm{dir}}_G(M_t)\rvert`$ に恒等一致する。よって全 $`t`$ での非負性 $`k - \lvert\partial^{\mathrm{dir}}_G(M_t)\rvert \ge 0`$ の最小値が $`b_w^{\mathrm{dir}}(G, \preceq)`$ となる。有界格子箱の閉部分スキームへの還元は $`c^\top x = M,\ x \in \mathbb{N}^n \implies 0 \le x_i \le M_i \iff \prod_{r=0}^{M_i}(x_i - r) = 0`$ から従う。□

**反例5.1c（有向星グラフ $`K_{1,3}`$ における無向カット幅 $`b_1 = 2`$ と最小初期資源数 $`k^* = b_1^{\mathrm{dir}} = 3`$ の乖離）.**
4 工程 $`V_{\mathrm{step}} = \{R_1, R_2, R_3, R_4\}`$（先行順序 $`R_1 \prec R_2 \prec R_3 \prec R_4`$, 3 本の一時資源辺はすべて $`s^-(e_i) = R_i \prec R_4 = s^+(e_i)`$）を幅 $`w = 1`$ で実行するとき、唯一の許容順序イデアル昇鎖は $`M_3 = \{R_1, R_2, R_3\}`$ で $`\lvert\partial^{\mathrm{dir}}_G(M_3)\rvert = 3`$ をとるため $`k^* = b_1^{\mathrm{dir}}(K_{1,3}, \preceq) = 3`$（$`k \le 2`$ では第 $`k+1`$ 段で進行不能）である。一方、先行順序を忘れた付録E（定理E.4）の無向星グラフ $`K_{1,3}`$ では順序 $`(R_1, R_2, R_4, R_3)`$ が許されて $`b_1(K_{1,3}) = 2 < 3 = k^*`$ となり、有向順序イデアル制限の不可欠性が示される。

**定理5.1d（冪零ジェットを保存する構文的有理 $`LDL^\top`$ SOS と任意の Noether 可換環上の 2 段単位イデアル二分法 —— 問題24.8 後半の解決）.**
1. **（構文的有理 $`LDL^\top`$ SOS の冪零保持健全性とガード付き操作の 3 階層分類）** 多項式イデアル $`I = (f_1, \dots, f_s) \subseteq \mathbb{Q}[x_1, \dots, x_n]`$ と不等式ガード $`g_1(x) \ge 0, \dots, g_r(x) \ge 0`$ の下で、根基や実根基を一切取らない**構文的有理 $`LDL^\top`$ 平方和（SOS）恒等式**
   ```math
   B(x) \;=\; m(x)^\top L\, D\, L^\top m(x) \;+\; \sum_{k=1}^r \bigl(m_k(x)^\top L_k\, D_k\, L_k^\top m_k(x)\bigr)\, g_k(x) \;+\; \sum_{\ell=1}^s q_\ell(x)\, f_\ell(x) \;\in\; \mathbb{Q}[x_1, \dots, x_n]
   ```
   （$`L, L_k`$ は対角成分 $`1`$ の有理単位下三角行列、$`D, D_k`$ は非負有理対角行列、$`q_\ell \in \mathbb{Q}[x]`$）が成立するとする。このとき任意の平方非負な半順序可換 $`\mathbb{Q}`$-代数 $`(A, \ge)`$ ——とりわけ辞書式全順序 $`a + b\varepsilon \ge 0 \iff (a > 0) \lor (a = 0 \land b \ge 0)`$ を備えた**非アルキメデス順序双対数環 $`R_\varepsilon := \mathbb{Q}[\varepsilon]/(\varepsilon^2)`$**（$`\varepsilon > 0,\ \varepsilon^2 = 0`$）——の任意の許容試験点 $`x^* \in A^n`$（$`f_\ell(x^*) = 0,\ g_k(x^*) \ge 0`$）上で厳密に $`B(x^*) \ge 0`$ が保存される。
   さらに各遷移が $`V(I)`$ を保ち（$`f_\tau^*(I) \subseteq I`$）、上記と同形式の構文的有理 $`LDL^\top`$ SOS 多項式 $`\mathrm{SOS}_0(x),\ \mathrm{SOS}_\tau(x),\ \mu_{\tau, k}(x)`$ による構文的ランキング減少恒等式 $`V(x) - V(f_\tau(x)) - 1 = \mathrm{SOS}_\tau(x) + \sum_k \mu_{\tau, k}(x) g_{\tau, k}(x) \pmod{I}`$ および $`V(x) = \mathrm{SOS}_0(x) \pmod{I}`$ が与えられれば、$`V(I)`$ 上の初期点 $`x(0)`$ からの連続有効遷移回数は $`\lfloor \mathrm{st}(V(x(0))) \rfloor`$（$`\mathbb{Q}`$ 値点では $`\lfloor V(x(0)) \rfloor`$、$`R_\varepsilon`$ 値点では有理標準部 $`\mathrm{st}`$ の床関数）以下に有界化される。これにより問題24.8 後半の有限制御ガード付き多項式操作族は、次の 3 階層へ分類される：
   - (i) **厳密決定可能クラス**：正の保存則下の $`\mathrm{Spec}\,\mathbb{Z}`$ 上有限（相対次元 $`0`$）な有界格子箱の閉部分スキームへの還元・アフィン束・有向順序イデアル上の動的計画；
   - (ii) **多項式時間検算可能な有理 $`LDL^\top`$ SOS / 線形バリア証明書クラス**；
   - (iii) **決定不能クラス**：零判定ガード $`x_i = 0`$ vs $`x_i \ge 1`$ による 2 カウンタ Minsky 機械符号化を含む一般非有界系（偽の成立判定を避け未決とする）。
2. **（任意の Noether 可換環上の 2 段単位イデアル二分法と全遷移列にわたる目標到達可能性 $`\mathrm{AG}\,\mathrm{EF}\,\mathrm{Goal}`$ の判定）** $`R \neq 0`$ を**任意の Noether 可換環**（代数閉体仮定も Nullstellensatz も課さない）とし、有限制御集合 $`C_{\mathrm{ctrl}}`$ の各モード $`c`$ 上の Noether $`R`$-代数 $`A_c`$（例：$`R`$ 上有限生成可換代数）が定めるアフィン状態スキームを $`X_c = \mathrm{Spec}\,A_c`$、有限遷移族を $`\tau: c \to c'`$（$`f_\tau^*: A_{c'} \to A_c`$）、目標未達閉部分スキームを $`V(I^{(1)}_{c, 0}) \subseteq X_c`$ とする。
   - **（第1段）** 引き戻し昇鎖 $`I^{(1)}_{c, L+1} := I^{(1)}_{c, L} + \sum_{\tau: c \to c'} f_\tau^*(I^{(1)}_{c', L}) \subseteq A_c`$ は Noether 性により有限段 $`m_0`$ で安定し、$`\mathrm{Trap}_c := V(I^{(1)}_{c, m_0}) \subseteq X_c`$ は全有限遷移列の下で恒久的に目標未達にとどまる閉部分スキームに一致する。Krull の極大イデアル存在定理 $`\mathrm{Spec}(A_c / I^{(1)}_{c, m_0}) = \varnothing \iff 1 \in I^{(1)}_{c, m_0}`$ により、$`X_c`$ 全域が目標到達可能領域 $`\mathrm{EF}\,\mathrm{Goal}`$ に属するための**必要十分条件**は $`1 \in I^{(1)}_{c, m_0}`$ である。
   - **（第2段）** 各 $`I^{(1)}_{c, m_0} = (e_c)`$ が冪等元 $`e_c^2 = e_c \in A_c`$ で生成される場合、補空間自体が閉部分スキーム $`\mathrm{Viable}_c := X_c \setminus \mathrm{Trap}_c = V(1 - e_c)`$ となる（なお冪等生成条件は、体 $`k`$ 上の離散 $`\{0, 1\}`$ 制御系、または $`\mathrm{char}(k) = 0`$ もしくは $`\mathrm{char}(k) > \max_i M_i`$ の体 $`k`$ 上で有界格子箱が定める $`0`$ 次元被約閉部分スキームで常に成り立つ）。このとき $`I^{(2)}_{c, 0} := (1 - e_c)`$ から構成した第 2 段安定イデアル $`I^{(2)}_{c, m_1}`$ が初期状態閉部分スキーム $`Z_{\mathrm{init}, c} = V(I_{\mathrm{init}, c})`$ に対して $`I^{(2)}_{c, m_1} \subseteq I_{\mathrm{init}, c}`$（全 $`c`$）を満たすことが、任意の長さの遷移列にわたり常に目標到達可能性を維持する（$`\mathrm{AG}\,\mathrm{EF}\,\mathrm{Goal}`$）ための必要十分条件を与える。

**証明.**
**(1)** $`R_\varepsilon = \mathbb{Q}[\varepsilon]/(\varepsilon^2)`$ において $`(a + b\varepsilon)^2 = a^2 + 2ab\varepsilon`$ は $`a \neq 0 \implies a^2 > 0`$、$`a = 0 \implies 0 \ge 0`$ より常に辞書式非負であり、非負元の積も非負ゆえ平方非負半順序可換 $`\mathbb{Q}`$-代数をなす。よって $`u := L^\top m(x^*),\ u^{(k)} := L_k^\top m_k(x^*)`$ を代入すれば $`B(x^*) = \sum_j d_j u_j^2 + \sum_k (\sum_j d_{k,j}(u^{(k)}_j)^2)g_k(x^*) \ge 0`$ が根基操作なしに成立する。ランキング減少恒等式も $`f_\tau^*(I) \subseteq I`$ の下で $`0 \le V(x(T)) \le V(x(0)) - T`$ から $`T \le \lfloor \mathrm{st}(V(x(0))) \rfloor`$ を与え、一般非有界系の決定不能性は Minsky の 2 カウンタ機械停止問題（Minsky 1967）の次数 1 ガード付きアフィン符号化から従う。

**(2)** 第24章 定理24.4を多成分アフィンスキーム $`\bigsqcup_{c \in C_{\mathrm{ctrl}}} X_c`$ へ適用すれば $`\mathrm{Trap}_c = V(I^{(1)}_{c, m_0})`$ の試験環値点特徴づけが得られ、任意の単位的可換環 $`B`$ で $`\mathrm{Spec}\,B = \varnothing \iff 1 = 0 \in B`$ であることから $`1 \in I^{(1)}_{c, m_0}`$ の二分法を得る。冪等生成 $`I^{(1)}_{c, m_0} = (e_c)`$ の下では環直積分解 $`A_c \cong A_c/(e_c) \times A_c/(1 - e_c)`$ により $`X_c = V(e_c) \sqcup V(1 - e_c)`$ と開閉直和分解されるため、$`\mathrm{Viable}_c = V(1 - e_c)`$ へ再度定理24.4を適用して第 2 段包含条件を得る。□

**反例5.1e（実根基 Positivstellensatz が冪零双対数ジェット $`x = \varepsilon`$ を消滅させる最小例 —— 第24章 例24.6 の半代数版）.**
$`\mathbb{Q}[x]`$ 上で等式イデアル $`I = (x^2)`$ と不等式 $`B(x) = -x \ge 0`$ を考える。実数点集合は $`V_{\mathbb{R}}(x^2) = \{0\}`$ のみであり、実根基 $`\sqrt[\mathrm{re}]{(x^2)} = (x)`$ を許す古典 Positivstellensatz は $`(-x)^2 = x^2 \in I`$ によって $`B(x) \ge 0`$ を真と判定する。しかし順序双対数環 $`R_\varepsilon = \mathbb{Q}[\varepsilon]/(\varepsilon^2)`$ 上の許容試験点 $`x^* = \varepsilon \in V(I)(R_\varepsilon)`$（$`\varepsilon^2 = 0`$）では $`B(\varepsilon) = -\varepsilon < 0`$ と厳密に不成立であり、定理5.1d(1) の対偶通り $`-x`$ は $`(x^2)`$ を法とする構文的有理 $`LDL^\top`$ SOS 表示を持たない。

---

### 5.2 非可換道代数表現の King $`\theta`$-安定性・トロピカル残余化 Hankel 実現・アフィン変換列における $`m = n \implies 1 + \binom{n}{2}`$ の相転移定理

**設定5.2a（非可換道代数商の表現スタック・King $`\theta`$-安定性・トロピカル残余化 Hankel 半加群）.**
1. 有限箙 $`Q = (Q_0, Q_1, s, t)`$ の道代数商 $`\mathcal{A} := R\langle Q\rangle / I_{\mathrm{NC}}`$ と次元ベクトル $`\boldsymbol{n} = (n_v)_{v \in Q_0} \in \mathbb{N}^{Q_0}`$ に対し、Kontsevich–Rosenberg 表現アフィンスキーム $`\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A}) \hookrightarrow \prod_{a \in Q_1} \mathrm{Hom}_R(R^{n_{s(a)}}, R^{n_{t(a)}})`$ を同型群 $`G_{\boldsymbol{n}} := (\prod_{v \in Q_0} \mathrm{GL}_{n_v, R})/\mathbb{G}_m^{\mathrm{diag}}`$ の共役作用で割った Artin 商スタックを $`\mathcal{M}_{\boldsymbol{n}}(\mathcal{A}) := [\mathrm{Rep}_{\boldsymbol{n}}(\mathcal{A}) / G_{\boldsymbol{n}}]`$ と置く。
   体 $`k`$ 上で $`\theta \cdot \boldsymbol{n} = 0`$ なる重み $`\theta \in \mathbb{Z}^{Q_0}`$ に対し、すべての非零な真部分表現 $`0 \subsetneq E' \subsetneq E`$ で $`\theta \cdot \dim E' \ge 0`$（狭義には $`> 0`$）を満たす表現 $`E`$ を **King $`\theta`$-半安定（狭義には $`\theta`$-安定）** と呼ぶ（King 1994）。
2. トロピカル半環 $`\mathbb{Z}_{\max} := (\mathbb{Z} \cup \{-\infty\}, \oplus, \odot)`$（$`a \oplus b := \max(a, b),\ a \odot b := a + b`$）上の形式級数 $`F: \Sigma^* \to \mathbb{Z}_{\max}`$ に対し、無限 Hankel 表を $`(H_F)_{u, v} := F(uv)`$（$`u, v \in \Sigma^*`$）と書く。

**命題5.2b（King $`\theta`$-安定性による非分裂単方向結合の分離と、古典 Hankel 階数発散に対するトロピカル残余化有限実現）.**
設定5.2aの下で、次が成り立つ。
1. **（非分裂単方向結合の分離）** 箙 $`Q = (1 \xrightarrow{a} 2)`$, $`\boldsymbol{n} = (1, 1)`$ において、アフィン GIT 商 $`\mathrm{Spec}(k[a]^{G_{(1,1)}}) = \mathrm{Spec}\,k`$ は非分裂拡大 $`E_{a \neq 0}`$（$`0 \to S_2 \to E_{a \neq 0} \to S_1 \to 0`$ 非分裂）と直和 $`E_0 = S_1 \oplus S_2`$ を同一の 1 点に同一視する。これに対し重み $`\theta = (-1, +1)`$ を入れれば、$`E_{a \neq 0}`$ の唯一の非零な真部分表現は $`S_2`$（$`\theta \cdot \dim S_2 = +1 > 0`$）ゆえ**狭義 $`\theta`$-安定**となる一方、$`E_0`$ は部分表現 $`S_1`$（$`\theta \cdot \dim S_1 = -1 < 0`$）により **$`\theta`$-不安定** として除外され、$`\mathcal{M}_{(1,1)}^{\theta\text{-st}}(kQ) \cong \mathbb{G}_m/\mathbb{G}_m \cong \mathrm{Spec}\,k`$ が非分裂拡大の同型類を分離スキームとして切り出す。
2. **（古典 Hankel 階数 $`+\infty`$ 発散とトロピカル残余化有限実現）** $`\Sigma = \{a, b\}`$ 上の最大値級数 $`F_{\max}(w) := \max(\lvert w\rvert_a, \lvert w\rvert_b)`$ は $`\mathbb{Q}`$ 上の古典線形 Hankel 階数が **$`\mathrm{rank}_{\mathbb{Q}}(H_{F_{\max}}) = +\infty`$** に発散する（また減算切り捨て級数 $`F_{\mathrm{clamp}}(w) := \max(0, \lvert w\rvert_a - \lvert w\rvert_b)`$ は任意の非零可換環 $`R`$ 上で $`N \times N`$ 部分行列式 $`\det(\max(0, i-j+1)) = 1 \in R^\times`$ を持ち全標数で階数 $`+\infty`$ に発散する）。
   これに対し級数 $`F: \Sigma^* \to \mathbb{Z}_{\max}`$（空語を $`e_{\mathrm{emp}} \in \Sigma^*`$ と記す）において、シフト部分加群を生成する各行非自明な $`d`$ 本の行基底 $`R \in \mathbb{Z}_{\max}^{d \times \Sigma^*}`$（$`\forall j,\ \exists v \in \Sigma^*,\ R_{j, v} \neq -\infty`$）とその右シフト $`(R^{(c)})_{i, v} := R_{i, cv}`$ に対し、有効添字上の **$`\mathbb{Z}_{\max}`$-値残余商** $`(B \mathbin{/} A)_{i, j} := \inf_{\{v \in \Sigma^* \mid A_{j, v} \neq -\infty\}}(B_{i, v} - A_{j, v}) \in \mathbb{Z}_{\max}`$（下に非有界またはある $`A_{j, v} \neq -\infty`$ に対して $`B_{i, v} = -\infty`$ のとき $`-\infty`$）によって
   ```math
   \mu(c) := R^{(c)} \mathbin{/} R \;\in\; \mathbb{Z}_{\max}^{d \times d}, \qquad \alpha := H_{\{e_{\mathrm{emp}}\}, \Sigma^*} \mathbin{/} R \;\in\; \mathbb{Z}_{\max}^{1 \times d}, \qquad \beta_j := R_{j, e_{\mathrm{emp}}} \;\in\; \mathbb{Z}_{\max}
   ```
   を定める。これらがシフト閉包等式 $`\mu(c) \odot R = R^{(c)}`$（$`\forall c \in \Sigma`$）および $`\alpha \odot R = H_{\{e_{\mathrm{emp}}\}, \Sigma^*}`$ を満たせば、すべての語 $`w = c_1 \cdots c_L \in \Sigma^*`$ で厳密な $`d`$ 次元トロピカル実現 $`F(w) = \alpha \odot \mu(c_1) \odot \cdots \odot \mu(c_L) \odot \beta`$ が成立する。特に $`F_{\max}`$ は $`d = 2`$ の基底 $`R_{1, v} = \lvert v\rvert_a,\ R_{2, v} = \lvert v\rvert_b`$ 上の残余商により、非対角成分に $`-\infty`$ を持つ $`\alpha = (0, 0),\ \beta = (0, 0)^\top`$, $`\mu(a) = \begin{pmatrix}1 & -\infty \\ -\infty & 0\end{pmatrix},\ \mu(b) = \begin{pmatrix}0 & -\infty \\ -\infty & 1\end{pmatrix}`$ として厳密実現される（トロピカル因子分解階数 $`\mathrm{rank}_{\mathrm{trop}}(H_{F_{\max}}) = 2`$）。

**証明.**
**(1)** $`a \neq 0`$ では $`a(V_1) \subseteq V_2`$ より $`V_1 = k \implies V_2 = k`$ が強制され非零な真部分表現は $`S_2 = (0, k)`$ のみであるのに対し、$`a = 0`$ では $`S_1 = (k, 0)`$ が部分表現となることから従う。

**(2)** $`N \times N`$ 部分行列 $`A_N = (\max(i, j))_{0 \le i, j \le N-1}`$（$`N \ge 2`$）は隣接行差分の基本行変形により対角成分 $`(-1, \dots, -1, N-1)`$ の三角行列へ帰着され $`\lvert\det A_N\rvert = N - 1 \neq 0 \in \mathbb{Q}`$ を満たすため階数は $`+\infty`$ に発散する。一方、$`\mathbb{Z}_{\max}`$-値残余商は不等式 $`X \odot A \le B`$ の最大解を与え、$`X \odot A = B`$ が解を持つとき等号を達成するため、シフト関係 $`(R^{(c)})_{j, v} = R_{j, cv}`$ に沿う語長帰納法から $`\alpha \odot \mu(c_1) \cdots \mu(c_L) \odot \beta = (\alpha \odot R)_{c_1\cdots c_L} = F(w)`$ が全語で成立する。$`F_{\max}`$ では $`\inf_{v}(\lvert cv\rvert_a - \lvert v\rvert_b) = -\infty`$（$`v = b^k,\ k \to \infty`$）により非対角の $`-\infty`$ が導出され、$`\max(\lvert w\rvert_a, \lvert w\rvert_b)`$ と一致する。□

**定理5.2c（非可換アフィン変換列における 4 領域の相転移定理 —— 指数下界 $`(3^n-1)/2`$ から臨界点 $`m = n`$ の二次下界 $`1 + \binom{n}{2}`$ への遷移）.**
$`n \ge 2`$ 個の記号集合 $`\Sigma = \{0, 1, \dots, n - 1\}`$ の各々に共通整数倍率 $`m \in \mathbb{Z}_{\ge 1}`$ と非負整数定数項 $`b_i \in \mathbb{Z}_{\ge 0}`$ を持つアフィン変換 $`f_i(x) := m x + b_i`$ を割り当て、初期非負整数入力を $`x_0 \in \mathbb{Z}_{\ge 0}`$、**入力パラメータの総和**を $`T_{\mathrm{in}}(x_0, \boldsymbol{b}) := x_0 + \sum_{i=0}^{n-1} b_i`$ と定める。語 $`w = (i_1, \dots, i_L) \in \Sigma^*`$（$`x_t = f_{i_t}(x_{t-1})`$）の単一出力整数は $`y(w) := (f_{i_L} \circ \cdots \circ f_{i_1})(x_0) = m^L x_0 + \sum_{t=1}^L b_{i_t} m^{L-t}`$ であり、各文字を高々 2 回ずつ昇順に含む語集合（$`3^n`$ 語）を $`\mathcal{W}_{\mathrm{fix}} := \{0^{u_0} 1^{u_1} \cdots (n-1)^{u_{n-1}} \mid \boldsymbol{u} \in \{0, 1, 2\}^n\} \subset \Sigma^*`$ と置く。このとき倍率 $`m`$ に沿って次の 4 領域の相転移が成立する：

1. **（領域 0：可換加算領域 $`m = 1`$ の順序不変性と指数下界 $`(3^n - 1)/2`$）** $`m = 1`$ では $`y(w) = x_0 + \sum_{i=0}^{n-1} \lvert w\rvert_i b_i`$ はアーベル化重複度にのみ依存して異なる語順序を一切識別できず、かつ $`\mathcal{W}_{\mathrm{fix}}`$ を分離する任意の $`(x_0, \boldsymbol{b}) \in \mathbb{Z}_{\ge 0}^{n+1}`$ は $`T_{\mathrm{in}}(x_0, \boldsymbol{b}) \ge (3^n - 1)/2`$ を満たす（等号は $`x_0 = 0,\ \{b_i\} = \{1, 3, \dots, 3^{n-1}\}`$ に限る）。
2. **（二次下界：$`m \ge 2`$）** 任意の $`m \ge 2`$ において、$`\mathcal{W}_{\mathrm{fix}}`$（したがって $`\Sigma^*`$）上で $`w \mapsto y(w)`$ が単射となる任意の $`(x_0, \boldsymbol{b}) \in \mathbb{Z}_{\ge 0}^{n+1}`$ は絶対下界
   ```math
   T_{\mathrm{in}}(x_0, \boldsymbol{b}) \;\ge\; 1 + \binom{n}{2} \;=\; 1 + \frac{n(n-1)}{2}
   ```
   を満たし、等号成立の必要条件は $`x_0 = 1`$ かつ $`\{b_0, \dots, b_{n-1}\} = \{0, 1, \dots, n - 1\}`$（標準 $`m`$ 進アフィン配置）である。
3. **（定数倍率の指数下界と $`2 \le m \le n - 2`$ におけるアフィン関係式の二分法）**
   - **(3a)** 任意の固定 $`m \ge 2`$ と $`n \ge 1`$ に対し、$`\mathcal{W}_{\mathrm{fix}}`$ を分離する任意の配置の最大定数項は $`R(m) := 1 + m^{-1} + m^{-2} > 1`$ を底とする指数下界 $`\max_i b_i \ge (m - 1)\bigl(\frac{R(m)^n}{2n + 1} - 1\bigr)`$ を満たす。
   - **(3b)** $`n \ge 4`$ かつ $`2 \le m \le n - 2`$ のとき、$`\{b_0, \dots, b_{n-1}\} = \{0, 1, \dots, n-1\}`$（$`b_{i_k} = k`$）のいかなる置換と任意の $`x_0 \in \mathbb{R}`$ に対しても、**アフィン関係式の二分法**
     ```math
     \bigl(i_0 < i_{m+1} \;\Longrightarrow\; f_{i_{m+1}} \circ f_{i_0} \equiv f_{i_1}^2\bigr) \;\lor\; \bigl(i_{m+1} < i_0 \;\Longrightarrow\; f_{i_0} \circ f_{i_{m+1}} \equiv f_{i_m}^2\bigr)
     ```
     が成立して $`\mathcal{W}_{\mathrm{fix}}`$ 内に必ず衝突を生むため、二次下界 $`1 + \binom{n}{2}`$ は達成不可能である。
4. **（第1臨界点 $`m = n - 1`$ と第2臨界点 $`m = n`$ における自由モノイド全域での単射性）** 標準 $`m`$ 進アフィン配置 $`(x_0; b_0, \dots, b_{n-1}) = (1; 0, 1, \dots, n - 1)`$（$`T_{\mathrm{in}} = 1 + \binom{n}{2}`$）を取るとき：
   - **(4a) 第1臨界点 $`m = n - 1`$**：$`n \ge 4`$（$`m \ge 3`$）において $`\mathcal{W}_{\mathrm{fix}}`$ の全 $`3^n`$ 語上で**単射**となり最小入力総和が指数から二次へ移行する（$`n = 3, m = 2`$ では $`y(00) = 4 = y(2)`$ とその後続 $`y(002) = 10 = y(22)`$ の 2 組の衝突が残る）が、自由モノイド $`\Sigma^*`$ 上では全 $`n \ge 3`$ で関係式 $`(f_0 \circ f_1)(x) = m^2 x + m = (f_{n-1} \circ f_0)(x)`$ により語 $`(1, 0)`$ と $`(0, n-1)`$ が衝突する。
   - **(4b) 第2臨界点 $`m = n`$**：**すべての $`n \ge 2`$**（および任意の $`m \ge n`$）において、出力は最上位桁に $`1`$ を持つ $`m`$ 進位置記数展開
     ```math
     y(i_1, i_2, \dots, i_L) \;=\; m^L + \sum_{t=1}^L i_t\, m^{L - t} \;=\; \overline{1\, i_1\, i_2\, \dots\, i_L}_{(m)}
     ```
     となり、**長さ無制限の自由モノイド $`\Sigma^* = \{0, 1, \dots, n - 1\}^*`$ 全域で単射**となる（単一整数 $`y \ge 1`$ から語長 $`L = \lfloor \log_m y \rfloor`$ と全記号列が一意に復号される）。

**証明.**
**(1)** $`m = 1`$ で $`3^n`$ 個の部分和 $`S(\boldsymbol{u}) \in [0, 2\sum b_i]`$ が相異なるための鳩の巣原理 $`2\sum b_i + 1 \ge 3^n`$ から従う。

**(2)** $`b_i = b_j`$（$`i < j`$）ならば $`y(i^2) = y(ij)`$ で衝突するため $`\{b_i\}`$ は相異なる $`n`$ 個の非負整数であり、昇順 $`0 \le b_{i_0} < \dots < b_{i_{n-1}}`$ で $`b_{i_k} \ge k`$ を満たす。$`b_{i_0} \ge 1`$ なら $`T_{\mathrm{in}} \ge \binom{n}{2} + n > 1 + \binom{n}{2}`$、$`b_{i_0} = 0`$ なら空語 $`\varepsilon`$ と語 $`(i_0)`$ の衝突 $`m x_0 = x_0`$ を避けるため $`x_0 \ge 1`$ が必須となって $`T_{\mathrm{in}} \ge 1 + \binom{n}{2}`$ を得る。

**(3a)** 長さ $`L`$ の語数 $`N_L`$ の母関数 $`\sum_{L=0}^{2n} N_L m^{-L} = (1 + m^{-1} + m^{-2})^n = R(m)^n`$ と、各 $`L`$-ファイバーでの値域幅 $`N_L \le 1 + B(m^L - 1)/(m - 1) \le (1 + \frac{B}{m-1})m^L`$ を辺々比較して $`R(m)^n \le (2n + 1)(1 + \frac{B}{m-1})`$ を得る。
**(3b)** $`m + 1 \le n - 1`$ より $`i_0, i_1, i_m, i_{m+1}`$ がすべて存在し、恒等式 $`(f_{i_{m+1}} \circ f_{i_0})(x) = m^2 x + m + 1 = f_{i_1}^2(x)`$ および $`(f_{i_0} \circ f_{i_{m+1}})(x) = m^2 x + m^2 + m = f_{i_m}^2(x)`$ により、$`i_0 < i_{m+1}`$ でも $`i_{m+1} < i_0`$ でも一方の対が $`\mathcal{W}_{\mathrm{fix}}`$ に属して衝突する。

**(4a)** $`m = n - 1 \ge 3`$ で前半 $`\boldsymbol{u}' = (u_0, \dots, u_{m-1})`$ の出力 $`Z(\boldsymbol{u}') = \overline{1\,i_1\dots i_{L'}}_{(m)}`$ は $`\boldsymbol{u}'`$ を一意に定め、$`Z \equiv 0 \pmod m \iff Z \in \{m, m^2\}`$ かつ常に $`Z + 1 \neq m`$（$`L'=0 \implies Z+1=2 < m`$, $`L' \ge 1 \implies Z+1 > m`$）を満たす。よって $`u_m = 0`$（$`y = Z`$）、$`u_m = 1`$（$`y = m(Z+1) \ge 2m,\ y \neq m^2`$）、$`u_m = 2`$（$`y = m(m(Z+1)+1) > m^2`$）の 3 場合間で $`y`$ の値域は一切交わらず（$`u_m=1`$ と $`u_m=2`$ の一致 $`Z_1 = m(Z_2 + 1)`$ も $`Z_1 \in \{m, m^2\}`$ と矛盾）、全 $`3^n`$ 語で単射となる。
**(4b)** $`m \ge n \ge 2`$ では全文字が真の $`m`$ 進桁 $`0 \le i_t \le m - 1`$ に収まるため $`m^L \le y(w) < 2m^L \le m^{L+1}`$ が成り立ち、$`L = \lfloor \log_m y(w) \rfloor`$ と $`y(w) - m^L`$ の $`m`$ 進展開の一意性から全自由モノイド $`\Sigma^*`$ 上で単射となる。□

**例5.2d（$`n = 3`$ における非可換語列 $`(1, 2, 1)`$ と $`(1, 1, 2)`$ の単一整数出力による分離）.**
$`n = 3`$ において、可換最適三進配置（$`m = 1, x_0 = 0, \boldsymbol{b} = (1, 3, 9)`$, 入力総和 $`T_{\mathrm{in}} = 13`$）では $`y(1, 2, 1) = 15 = y(1, 1, 2)`$ と衝突するが、第2臨界点の標準 $`3`$ 進アフィン配置（$`m = 3, x_0 = 1, \boldsymbol{b} = (0, 1, 2)`$, 入力総和 $`T_{\mathrm{in}} = 1 + \binom{3}{2} = 4 < 13`$）では $`y(1, 2, 1) = \overline{1121}_{(3)} = 43 \neq 41 = \overline{1112}_{(3)} = y(1, 1, 2)`$ と最小入力総和 $`4`$ の単一出力整数で一意に復号される。

---

### 5.3 高次冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$・2 プレイヤー交互ゲームの Weil 制限不動点 $`\mathcal{A}_{\min}`$・5 段依存一般化代数理論 $`\mathbb{G}_{\mathrm{PCC}}`$

**定理5.3a（高次冪等完備化 $`\mathrm{Idem}(W^{-1}\mathcal{C})`$ による細分正規化とコホモロジー不変性）.**
1. 小圏（または小 $`\infty`$-圏）$`\mathcal{C}`$ と内部分割射の部分圏 $`W \subseteq \mathcal{C}`$ に対し、Dwyer–Kan 局所化 $`L_W: \mathcal{C} \to W^{-1}\mathcal{C}`$ と高次 Karoubi 冪等完備化 $`\iota_{\mathrm{Idem}}: W^{-1}\mathcal{C} \hookrightarrow \mathrm{Idem}(W^{-1}\mathcal{C})`$（Lurie *HTT* §4.4.5）を構成すると、引き戻し関手は前層 $`\infty`$-トポス［および $`\mathbb{Z}`$-加群安定 $`\infty`$-圏］の圏同値
   ```math
   \iota_{\mathrm{Idem}}^*:\; \mathrm{PSh}\bigl(\mathrm{Idem}(W^{-1}\mathcal{C})\bigr) \;\xrightarrow{\;\sim\;}\; \mathrm{PSh}(W^{-1}\mathcal{C}) \;\xrightarrow{\;\sim\;}\; \mathrm{PSh}_W(\mathcal{C})
   ```
   を与え、任意の $`W`$-不変複体の大域コホモロジーを細分・レトラクト分裂の下で標準擬同型まで不変に保つ。
2. 有限有向グラフ $`(V_{\mathcal{C}}, E_{\mathcal{C}})`$ 上の自由圏 $`\mathcal{C} = \mathrm{Free}(V_{\mathcal{C}}, E_{\mathcal{C}})`$ において内部分割矢集合 $`W \subseteq E_{\mathcal{C}}`$ が森（無向閉路を含まない部分グラフ）をなすとき、$`(V_{\mathcal{C}}, W)`$ の弱連結成分を単一対象へ縮約した自由 1-圏 $`\mathrm{Free}(V_{\mathcal{C}}/{\sim_W},\, E_{\mathcal{C}} \setminus W)`$ は Dwyer–Kan 局所化 $`W^{-1}\mathcal{C}`$ と $`\infty`$-圏として同値となり、(1) のコホモロジー不変性を保持する。なお $`W`$ が平行矢 $`u \rightrightarrows v`$ 等の無向閉路を含む場合は $`W^{-1}\mathcal{C} \simeq B\mathbb{Z}`$ が非自明な $`H^1 \cong \mathbb{Z}`$ を生むため、森の仮定は 1-圏商との一致に本質的である。
   さらに非結合的な演算子節点を持つ有限基底項有向非巡回グラフ $`\mathcal{G}`$ と有限基底等式集合 $`\mathcal{E}_{\mathrm{eq}}`$（$`w \in W`$ に対する端点同一視 $`s(w) \equiv t(w)`$ を含む）に対しては、弱連結成分縮約と合同閉包により、総入力サイズ $`N := \lvert \mathcal{G}\rvert + \lvert \mathcal{E}_{\mathrm{eq}}\rvert`$ に対し時間計算量 $`O(N \log N)`$ で一意な最小合同商表示へ合流する。

**証明.**
**(1)** 空間の $`\infty`$-圏 $`\mathcal{S}`$［および $`\mathbf{D}(\mathbb{Z})`$］は冪等完備であるため、Lurie *HTT* Proposition 5.1.4.9 および Dwyer–Kan 局所化の普遍性から引き戻しによる圏同値と $`W`$-不変複体の大域切断保存が従う。

**(2)** 1 次元単体的集合 $`(V_{\mathcal{C}}, E_{\mathcal{C}})`$ は離散端点集合 $`(E_{\mathcal{C}} \setminus W) \times \partial\Delta^1`$ に沿う $`(V_{\mathcal{C}}, W)`$ と $`(E_{\mathcal{C}} \setminus W) \times \Delta^1`$ の $`\mathrm{Cat}_\infty`$ におけるホモトピー余引き戻しであり、左随伴である局所化はホモトピー余極限と交換する。$`W`$ が森のとき $`(V_{\mathcal{C}}, W)`$ の各弱連結成分は可縮な木であるため、その groupoid 完備化は離散集合 $`\pi_0(V_{\mathcal{C}}, W) = V_{\mathcal{C}}/{\sim_W}`$ と同値となり、$`W^{-1}\mathcal{C} \simeq \mathrm{Free}(V_{\mathcal{C}}/{\sim_W},\, E_{\mathcal{C}} \setminus W)`$ が従う。また有限基底項有向非巡回グラフ $`\mathcal{G}`$ 上で有限基底等式集合 $`\mathcal{E}_{\mathrm{eq}}`$ が生成する最小合同商は、弱連結成分の統合と Downey–Sethi–Tarjan（1980）の合同閉包アルゴリズムにより $`O(N \log N)`$（$`N = \lvert \mathcal{G}\rvert + \lvert \mathcal{E}_{\mathrm{eq}}\rvert`$）で一意に求まる。□

**定理5.3b（2 プレイヤー交互ゲームの Weil 制限 $`\Pi_{E/X}`$ と最弱環境仮定の閉部分スキーム $`\mathcal{A}_{\min}(\mathcal{G}; W_{\mathrm{req}})`$）.**
Noether 可換環 $`R`$ 上の Noether アフィン状態スキーム $`X = \mathrm{Spec}\,A`$ の上で、階数 $`r_E \ge 1`$ の有限局所自由全射 $`p_E: E = \mathrm{Spec}\,B_E \to X`$（環境パラメータ空間）、固有射 $`p_H: H \to E`$（応答空間）、次状態射 $`\tau_{\mathrm{next}}: H \to X`$、安全閉部分スキーム $`Z_{\mathrm{safe}} \hookrightarrow X`$ からなる 2 プレイヤー交互ゲーム $`\mathcal{G}`$ を与える。このとき：
1. $`E`$ の任意の閉部分スキーム $`Y = \mathrm{Spec}(B_E / J) \hookrightarrow E`$ に対し、$`p_E^*`$ の右随伴である **Weil 制限** $`\Pi_{E/X}(Y)`$ は $`X`$ の**閉部分スキーム**として表現され、冪零元を含むすべての試験 $`R`$-代数上で全称条件を厳密に特徴づける。
2. 固有射 $`p_H`$ に沿うスキーム論的閉像 $`\exists_{H/E}(Z) := \overline{p_H(Z)}^{\mathrm{sch}} \hookrightarrow E`$ と組み合わせた単調後退作用素 $`\mathbf{Pre}_{\forall\exists}(W) := W \cap \Pi_{E/X}(\exists_{H/E}(\tau_{\mathrm{next}}^{-1}(W)))`$ による降鎖 $`W_0 = Z_{\mathrm{safe}},\ W_{t+1} = \mathbf{Pre}_{\forall\exists}(W_t)`$ は $`A`$ の Noether 性により有限段 $`t^* < \infty`$ で最大必勝閉部分スキーム $`W_\infty = W_{t^*}`$ に安定する。また指定された不変閉部分スキーム $`W_{\mathrm{req}} \subseteq Z_{\mathrm{safe}}`$ に対する $`\mathcal{A}_{\min}(\mathcal{G}; W_{\mathrm{req}}) := \exists_{H/E}(\tau_{\mathrm{next}}^{-1}(W_{\mathrm{req}})) \hookrightarrow E`$ は、1 ステップ復帰応答が存在する環境点を幾何点台として包含最大（最弱）に切り出し、かつ射 $`\tau_{\mathrm{next}}^{-1}(W_{\mathrm{req}}) \to E`$ が経由する最小のスキーム論的閉像構造を備えた閉部分スキームを与える。

**証明.**
**(1)** $`X`$ の有限アフィン開被覆 $`\mathrm{Spec}\,A_{f_\nu}`$ 上で $`B_E \otimes_A A_{f_\nu} \cong \bigoplus_{\alpha=1}^{r_E} A_{f_\nu} e_{\nu, \alpha}`$ と自由基底を取り $`g \in J`$ を $`g = \sum_\alpha c_{\nu, \alpha}(g) e_{\nu, \alpha}`$ と展開すれば、任意の試験環 $`R_T`$ 上で $`J`$ の像が $`R_T \otimes_A B_E`$ で消える必要十分条件は全係数イデアル $`I_\nu = (c_{\nu, \alpha}(g))`$ の零化であり、米田の補題により $`X`$ の閉部分スキーム $`\Pi_{E/X}(Y)`$ に貼り合わさる（BLR *Néron Models* §7.6 Theorem 4）。

**(2)** Grothendieck 固有写像定理により $`\exists_{H/E}`$ は閉部分スキームを閉部分スキームへ送り、$`\mathbf{Pre}_{\forall\exists}`$ は定義イデアルの昇鎖を誘導して Noether 性により有限段停止する。固有射の閉像性から幾何点上で $`p_H(\tau_{\mathrm{next}}^{-1}(W_{\mathrm{req}})(\Omega)) = \mathcal{A}_{\min}(\mathcal{G}; W_{\mathrm{req}})(\Omega)`$ が一致し、最弱環境仮定を与える。□

**定義5.3c（5 段依存一般化代数理論 $`\mathbb{G}_{\mathrm{PCC}}`$ のソート階層と正当性等式判断）.**
Cartmell（1986）の意味における **5 段の依存ソート階層**を持つ一般化代数理論（GAT）$`\mathbb{G}_{\mathrm{PCC}}`$ を次で定める：
1. **第1段ソート** $`\vdash \mathsf{Ctx}\ \mathrm{sort}`$：項 $`\Gamma`$ は型付き語彙、基礎可換環族、有限セル表示対 $`(K, P = K_{\mathrm{fix}})`$（$`E_0, \mathsf{E}`$）、各セルの余面星 $`\mathrm{St}_K(\sigma) := \{\eta \in K \mid \sigma \le \eta\}`$ および接続 Law の局所接続索引 $`\mathrm{Inc}_K`$、網羅ファイバー族 $`\mathcal{F}_{\mathrm{exh}}`$、ならびに仕様の決定論的符号化写像 $`\mathrm{enc}`$ からなる有限基底文脈；
2. **第2段依存ソート** $`\Gamma : \mathsf{Ctx} \vdash \mathsf{LawSpec}(\Gamma)\ \mathrm{sort}`$：項 $`\Lambda = (\mathcal{L}, S, \mathcal{K}, h_{\mathrm{digest}})`$ は Law 系 $`\mathcal{L}`$（保護対象サイフォン Law 族 $`\mathcal{L}_{\mathrm{siph}} \subseteq \mathcal{L}`$ を含み、各 $`\ell_b \in \mathcal{L}_{\mathrm{siph}}`$ は変更前の有効な大域 Farkas バリア $`(\alpha_{0,b}^{\mathrm{pre}}, w_b^{\mathrm{pre}})`$ の台を併せた $`\mathrm{supp}(\ell_b) := \Sigma_b \cup \mathrm{supp}(w_b^{\mathrm{pre}})`$ を接続索引 $`\mathrm{Inc}_K`$ に登録する）、許可範囲 $`S \subseteq \mathsf{E}`$、Law ごとに直積分解された許容残差錐 $`\mathcal{K} = \prod_{\ell \in \mathcal{L}} \mathcal{K}_\ell \subseteq Y = \prod_{\ell \in \mathcal{L}} Y_\ell`$［定理4.1(1) の非結合条件を保証する直積錐；厳密ゼロ条件は $`\mathcal{K}_\ell = \{0\}`$］、およびダイジェスト $`h_{\mathrm{digest}} = \mathrm{enc}(\mathcal{L}, S, \mathcal{K})`$;
3. **第3段依存ソート** $`\Gamma, \Lambda \vdash \mathsf{Change}(\Gamma, \Lambda)\ \mathrm{sort}`$：項 $`\Delta = (x_t, \tau, x_{t+1}, K_{\mathrm{COI}}, \mathcal{L}_{\mathrm{active}}, h_\Delta)`$ は変更前後の実現 $`x_t, x_{t+1} = \tau(x_t)`$、影響領域の閉部分表示スライス $`K_{\mathrm{COI}} \subseteq K`$、対象 Law 部分集合 $`\mathcal{L}_{\mathrm{active}} \subseteq \mathcal{L}`$、および変更側が参照する仕様識別値 $`h_\Delta`$；
4. **第4段依存ソート** $`\Gamma, \Lambda, \Delta \vdash \mathsf{Witness}(\Gamma, \Lambda, \Delta)\ \mathrm{sort}`$：項 $`W`$ はスライス $`K_{\mathrm{COI}}`$ 上の充足変更に対する以下の決定論的検算データの有限組（展開済み双線形積項を含む総算術証跡サイズを $`\lvert W\rvert`$、生の疎因子サイズを $`\lvert W\rvert_{\mathrm{raw}}`$ と記し、直和 $`W_1 \oplus W_2`$ は各有限組の連接とする；なお双対不能証拠汎関数 $`\lambda`$ と SNF 単模乗数 $`(U, V)`$ は別構成子の反証証明書ソートが担う）からなる：
   - **(a)** 変更後実現の活性 Law 上の局所残差証跡 $`\delta_{\mathcal{L}_{\mathrm{active}}}(x_{t+1}) := (\delta_\ell(x_{t+1}))_{\ell \in \mathcal{L}_{\mathrm{active}}} \in \prod_{\ell \in \mathcal{L}_{\mathrm{active}}} Y_\ell`$（特にアフィン・コチェイン変更 $`\tau = \tau_h`$ の場合は $`x_{t+1}|_{K_{\mathrm{COI}}} = \tau_h(x_t|_{K_{\mathrm{COI}}})`$ を与える補正コチェイン $`h \in C^1_{S \cup E_0}(K_{\mathrm{COI}})`$）；
   - **(b)** スライス上の活性不等式ガード・SOS 不変量 Law に対する有理 $`LDL^\top`$ SOS 行列組 $`\{(L, D, \{L_k, D_k\}, \{q_\ell\})\}`$ と非零単項式対の積和証跡、および活性保護対象サイフォン族 $`B := \mathcal{L}_{\mathrm{active}} \cap \mathcal{L}_{\mathrm{siph}}`$（$`\Sigma_b \subseteq \mathrm{supp}(\ell_b) \subseteq K_{\mathrm{COI}}`$）に対する台が $`K_{\mathrm{COI}}`$ 内に局在した変更後 Farkas バリア対 $`\{(\alpha_{0,b}, w_b)\}_{b \in B}`$［$`(\alpha_{0,b}, w_b) \in \mathbb{Q}_{>0} \times \mathbb{Q}^n,\ \mathrm{supp}(w_b) \subseteq K_{\mathrm{COI}}`$］；
   - **(c)** 変更後実現 $`x_{t+1}|_{K_{\mathrm{COI}}}`$ のスライス内保護評価点族 $`\{y_p\}_{p \in P_{\mathrm{prot}}} \subseteq X(K_{\mathrm{COI}})`$（剰余体 $`\kappa(y_p)`$）における $`r_{J,p} := m_p - s_{\mathrm{gen},p}`$ 次ヤコビ部分行列 $`J_{\mathrm{sub}}(y_p)`$ の置換行列 $`(P_{J,p}, Q_{J,p})`$, 三角分解因子 $`(L_{J,p}, U_{J,p})`$（および非零積和証跡）、ならびにスライス上の保護層射に対する元の層上の変更後残差 $`\tilde{\omega} = \omega_t - \Delta_{\mathrm{rep}}`$（$`\mathrm{supp}(\Delta_{\mathrm{rep}}) \subseteq K_{\mathrm{COI}} \setminus P`$）の内部台局所コバウンダリ解消証跡 $`\alpha_t \in C^{q-1}(K_{\mathrm{COI}}, P \cap K_{\mathrm{COI}}; \mathcal{F}_t)`$；
   - **(d)** 上記 (b)・(c) の台を合わせた $`K_{\mathrm{inc}}(W) := (K_{\mathrm{COI}} \setminus P) \cup \bigcup_{b \in B} \mathrm{supp}(w_b) \cup \mathrm{supp}(\alpha_t)`$ 上の局所接続索引照合データ $`\mathrm{Inc}_K(K_{\mathrm{inc}}(W))`$ および $`\mathrm{supp}(\alpha_t)`$ の余面星データ $`\mathrm{St}_K(\mathrm{supp}(\alpha_t))`$。
5. **第5段依存ソート** $`\Gamma, \Lambda, \Delta, W \vdash \mathsf{Cert}(\Gamma, \Lambda, \Delta, W)\ \mathrm{sort}`$：構成子 $`\mathsf{mkCert}(\Gamma, \Lambda, \Delta, W)`$ は、決定可能な有限算術等式・不等式系 $`\mathsf{Verify}_{\mathrm{kern}}(\Gamma, \Lambda, \Delta, W) = \mathsf{true}`$（次の 4 条件の連言）が成り立つときに限り項を生成する：
   - **(C1: 変更台の包含・実現整合・仕様固定)** $`\mathrm{supp}(\tau) \subseteq (K_{\mathrm{COI}} \setminus P) \cap (S \cup E_0)`$（特に保護層射は $`\tau_*|_{K \setminus (K_{\mathrm{COI}} \setminus P)} = \mathrm{id}`$、$`\mathrm{supp}(\Delta_{\mathrm{rep}}) \subseteq K_{\mathrm{COI}} \setminus P`$）、$`x_{t+1}|_{K_{\mathrm{COI}}} = \tau(x_t)|_{K_{\mathrm{COI}}}`$（コチェイン変更 $`\tau = \tau_h`$ では $`\mathrm{supp}(h) \subseteq (K_{\mathrm{COI}} \setminus P) \cap (S \cup E_0)`$ かつ $`\delta_{\mathcal{L}_{\mathrm{active}}}(x_{t+1}) = (d^1_{K_{\mathrm{COI}}} h + \delta_{K_{\mathrm{COI}}}(x_t))|_{\mathcal{L}_{\mathrm{active}}}`$）、および $`h_\Delta = h_{\mathrm{digest}}`$；
   - **(C2: 影響領域・バリア台の非結合分離と網羅条件の確認)** 局所接続索引により $`\mathrm{Inc}_K(K_{\mathrm{inc}}(W)) \subseteq \mathcal{L}_{\mathrm{active}}`$（すなわち $`\forall \ell \in \mathcal{L} \setminus \mathcal{L}_{\mathrm{active}},\ \mathrm{supp}(\ell) \cap K_{\mathrm{inc}}(W) = \varnothing`$）かつ $`\mathrm{supp}(\mathcal{L}_{\mathrm{active}}) \subseteq K_{\mathrm{COI}}`$ であり、大域充足を主張する各ファイバー $`F`$ が $`F \in \mathcal{F}_{\mathrm{exh}}`$ に属する；
   - **(C3: 変更後実現の局所仕様充足・有理 SOS・Farkas バリア条件)** $`\delta_{\mathcal{L}_{\mathrm{active}}}(x_{t+1}) \in \mathcal{K}_{\mathcal{L}_{\mathrm{active}}} := \prod_{\ell \in \mathcal{L}_{\mathrm{active}}} \mathcal{K}_\ell`$、各 SOS 組における $`L, L_k`$ の単位下三角性・$`D, D_k \ge 0`$・多項式係数恒等式、および各 $`b \in B = \mathcal{L}_{\mathrm{active}} \cap \mathcal{L}_{\mathrm{siph}}`$ における $`\mathrm{supp}(w_b) \subseteq K_{\mathrm{COI}},\ \alpha_{0,b} > 0`$、活性遷移変化行列に対する $`S_{\mathrm{tr}, \mathcal{L}_{\mathrm{active}}} w_b \ge 0,\ (w_b)_i \le \alpha_{0,b}\ (\forall i \in \Sigma_b),\ (w_b)_l \le 0\ (\forall l \notin \Sigma_b),\ w_b^\top x_{t+1} \ge \alpha_{0,b} q_b`$；
   - **(C4: 変更後保護点でのヤコビ階数維持と核・余核相殺の排除)** 各 $`p \in P_{\mathrm{prot}}`$ について $`y_p = \pi_{\mathrm{prot},p}(x_{t+1}|_{K_{\mathrm{COI}}})`$, $`P_{J,p}, Q_{J,p}`$ が $`r_{J,p}`$ 次置換行列、$`L_{J,p}`$ が単位下三角行列、$`U_{J,p}`$ が上三角行列であって $`P_{J,p} J_{\mathrm{sub}}(y_p) Q_{J,p} = L_{J,p} U_{J,p}`$ かつ $`\prod_{r=1}^{r_{J,p}} (U_{J,p})_{rr} \in \kappa(y_p)^\times`$ を満たす。
     さらにスライス上の有限セル算術により保護層射の核が $`\mathcal{K}^{\ker}_\tau|_{K_{\mathrm{COI}}} = 0`$、$`\mathrm{supp}(\alpha_t) \subseteq K_{\mathrm{COI}} \setminus P`$、余面星包含 $`\mathrm{St}_K(\mathrm{supp}(\alpha_t)) \subseteq K_{\mathrm{COI}}`$（すなわち外部セパレータ $`\Sigma_{\partial, K_{\mathrm{COI}}}`$ 上での零化）、および元の層での変更後残差のコバウンダリ等式 $`\tilde{\omega}|_{K_{\mathrm{COI}}} = (\omega_t - \Delta_{\mathrm{rep}})|_{K_{\mathrm{COI}}} = d_{K_{\mathrm{COI}}}\alpha_t`$（定理4.6(2)(I)）が成り立つ。

**定理5.3d（$`\mathbb{G}_{\mathrm{PCC}}`$ 小カーネルの検算健全性・外部未走査の計算量と非交差並列変更の対称モノイダル合成 $`\boxplus`$）.**
定義5.3cの 5 段依存 GAT $`\mathbb{G}_{\mathrm{PCC}}`$ について、次が成り立つ。
1. **（健全性と外部未走査の小カーネル検算）** 変更前実現 $`x_t`$ が未変更外部の各 Law $`\ell \in \mathcal{L} \setminus \mathcal{L}_{\mathrm{active}}`$ について $`\delta_\ell(x_t) \in \mathcal{K}_\ell`$［外部保護サイフォン $`\ell_b \in \mathcal{L}_{\mathrm{siph}} \setminus \mathcal{L}_{\mathrm{active}}`$ に対する変更前バリア条件 $`(w_b^{\mathrm{pre}})^\top x_t \ge \alpha_{0,b}^{\mathrm{pre}} q_b`$ を含む］を満たし、かつ外部 $`K \setminus K_{\mathrm{COI}}`$ 上の保護層残差が $`\omega_t|_{K \setminus K_{\mathrm{COI}}} = 0`$ であるとする。
   このとき任意の整形式 5 つ組 $`\mathcal{P} = (\Gamma, \Lambda, \Delta, W, \pi)`$（$`\pi : \mathsf{Cert}(\Gamma, \Lambda, \Delta, W)`$）に対し、定理4.1・定理4.4・定理4.6・定理5.1b・定理5.1dにより、変更後実現 $`x_{t+1} = \tau(x_t)`$ は全領域 $`K`$ 上で仕様 $`\Lambda`$［$`\delta_K(x_{t+1}) \in \mathcal{K} = \prod_{\ell \in \mathcal{L}} \mathcal{K}_\ell`$、外部 $`K \setminus K_{\mathrm{COI}}`$ での無影響、および全保護サイフォン $`\mathcal{L}_{\mathrm{siph}}`$ の閾値維持を含む］を満たし、余分な退化成分によるヤコビ階数低下（$`\Delta s_{\mathrm{deg}}(y_p) > 0`$）および核層・余核層を介した見かけ上の消滅を含まない（大域相対コホモロジーで $`[\tilde{\omega}] = 0 \in H^q(K, P; \mathcal{F}_t)`$）。
   検証述語 $`\mathsf{Verify}_{\mathrm{kern}}`$ はイデアル基底計算・ガウス消去・半正定値計画探索を一切行わず、また外部 $`K \setminus K_{\mathrm{COI}}`$ を一切走査することなく、算術証跡サイズ $`\lvert W\rvert`$ に対して**線形時間 $`O(\lvert W\rvert)`$**（積和証跡を省略した生因子サイズ $`\lvert W\rvert_{\mathrm{raw}}`$ に対しては行列・疎多項式積のみの低次多項式時間、特に局所スライス活性階数 $`r_{J,p}`$ と単項式台が定数有界のとき $`O(\lvert W\rvert_{\mathrm{raw}})`$）の環・有理算術演算で決定論的に停止・判定される。
2. **（非交差変更の再求解ゼロ・外部サイズ非依存な対称モノイダル並列合成 $`\boxplus`$）** 同一の文脈 $`\Gamma`$・仕様 $`\Lambda`$・固定部分 $`P = K_{\mathrm{fix}}`$・共通始点 $`x_t`$ 上の 2 つの正当な証明付き変更 $`\mathcal{P}_1, \mathcal{P}_2`$ が、固定部分の外側で非交差条件 $`(K_{\mathrm{COI}, 1} \setminus P) \cap (K_{\mathrm{COI}, 2} \setminus P) = \varnothing`$ を満たすならば、(C1) より作用射の台は互いに素となって厳密に可換（$`\tau_1 \circ \tau_2 = \tau_2 \circ \tau_1`$）であり、連接直和証跡 $`W_1 \oplus W_2`$ を備えた合成変更
   ```math
   \mathcal{P}_1 \boxplus \mathcal{P}_2 \;:=\; \bigl(\Gamma,\; \Lambda,\; (x_t,\, \tau_1 \circ \tau_2,\, \tau_1(\tau_2(x_t)),\, K_{\mathrm{COI}, 1} \cup K_{\mathrm{COI}, 2},\, \mathcal{L}_{\mathrm{active},1} \cup \mathcal{L}_{\mathrm{active},2},\, h_{\mathrm{digest}}),\; W_1 \oplus W_2,\; \pi_1 \boxplus \pi_2\bigr)
   ```
   は再求解ゼロで自動的に $`\mathsf{Verify}_{\mathrm{kern}} = \mathsf{true}`$ を満たし、共通始点 $`x_t`$ 上の部分対称モノイダル合成をなす。

**証明.**
**(1)** (C1) より $`\mathrm{supp}(\tau) \subseteq K_{\mathrm{COI}} \setminus P \subseteq K_{\mathrm{inc}}(W)`$ であり、(C2) より任意の外部 Law $`\ell \in \mathcal{L} \setminus \mathcal{L}_{\mathrm{active}}`$ は $`\mathrm{supp}(\ell) \cap (K_{\mathrm{COI}} \setminus P) = \varnothing`$ を満たすため、$`x_{t+1}|_{\mathrm{supp}(\ell)} = x_t|_{\mathrm{supp}(\ell)}`$ ゆえ $`\delta_\ell(x_{t+1}) = \delta_\ell(x_t) \in \mathcal{K}_\ell`$ が保たれる。これと (C3) の $`\delta_{\mathcal{L}_{\mathrm{active}}}(x_{t+1}) \in \prod_{\ell \in \mathcal{L}_{\mathrm{active}}} \mathcal{K}_\ell`$ および直積分解 $`\mathcal{K} = \prod_{\ell \in \mathcal{L}} \mathcal{K}_\ell`$（定理4.1(1)・(3)）により、$`\delta_K(x_{t+1}) \in \mathcal{K}`$ が $`K`$ 全域で従う。

また活性保護サイフォン $`b \in B = \mathcal{L}_{\mathrm{active}} \cap \mathcal{L}_{\mathrm{siph}}`$ については、(C2) の $`\mathrm{Inc}_K(\mathrm{supp}(w_b)) \subseteq \mathcal{L}_{\mathrm{active}}`$ より任意の外部非活性遷移 $`r \notin \mathcal{L}_{\mathrm{active}}`$ が $`\mathrm{supp}(r) \cap \mathrm{supp}(w_b) = \varnothing`$ ゆえ未走査で $`(S_{\mathrm{tr}} w_b)_r = 0 \ge 0`$ を満たし、(C3) の $`S_{\mathrm{tr}, \mathcal{L}_{\mathrm{active}}} w_b \ge 0`$ および $`w_b^\top x_{t+1} \ge \alpha_{0,b} q_b`$ と合わせて定理5.1b(2) の閾値維持を保証する。

一方、非活性の外部保護サイフォン $`\ell_b \in \mathcal{L}_{\mathrm{siph}} \setminus \mathcal{L}_{\mathrm{active}}`$ は $`\mathrm{supp}(\ell_b) = \Sigma_b \cup \mathrm{supp}(w_b^{\mathrm{pre}})`$ が $`K_{\mathrm{inc}}(W) \supseteq K_{\mathrm{COI}} \setminus P`$ と交わらないため、$`x_{t+1}|_{\mathrm{supp}(w_b^{\mathrm{pre}})} = x_t|_{\mathrm{supp}(w_b^{\mathrm{pre}})}`$ かつ $`h_\Delta = h_{\mathrm{digest}}`$ より $`(w_b^{\mathrm{pre}})^\top x_{t+1} = (w_b^{\mathrm{pre}})^\top x_t \ge \alpha_{0,b}^{\mathrm{pre}} q_b`$ および $`S_{\mathrm{tr}} w_b^{\mathrm{pre}} \ge 0`$ が外部未走査のまま保存され、SOS 恒等式（定理5.1d(1)）と合わせて大域不変性が従う。

(C4) では置換行列 $`P_{J,p}, Q_{J,p}`$（$`\det = \pm 1`$）・単位下三角行列 $`L_{J,p}`$（$`\det = 1`$）・上三角行列 $`U_{J,p}`$ により $`\det J_{\mathrm{sub}}(y_p) = \pm \prod_{r=1}^{r_{J,p}}(U_{J,p})_{rr} \in \kappa(y_p)^\times`$ が従うため、$`\mathrm{rank}_{\kappa(y_p)} J_z(y_p) \ge r_{J,p} = m_p - s_{\mathrm{gen},p} \iff \Delta s_{\mathrm{deg}}(y_p) \le 0`$（定理4.6(1)）が保証される。

さらに $`\tau_*|_{K \setminus (K_{\mathrm{COI}} \setminus P)} = \mathrm{id}`$ より $`\mathcal{K}^{\ker}_\tau = 0`$ が $`K`$ 全域で成り立ち、$`\mathrm{supp}(\alpha_t) \subseteq K_{\mathrm{COI}} \setminus P`$ と余面星条件 $`\mathrm{St}_K(\mathrm{supp}(\alpha_t)) \subseteq K_{\mathrm{COI}}`$ から、零延長 $`\tilde{\alpha}_t := j_{\mathrm{COI}, !}(\alpha_t) \in C^{q-1}(K, P; \mathcal{F}_t)`$ は外部セル $`\tau_q \in K_q \setminus K_{\mathrm{COI}, q}`$ のいかなる面にも台を持たず $`(d_K \tilde{\alpha}_t)(\tau_q) = 0 = \tilde{\omega}(\tau_q)`$ を満たす。よって $`d_K \tilde{\alpha}_t = \tilde{\omega}`$ が $`C^q(K, P; \mathcal{F}_t)`$ 全域で成立して定理4.6(2)(I)（核・余核相殺の排除）を保証し、すべての検査は $`\lvert K \setminus K_{\mathrm{COI}}\rvert`$ に依存せず $`O(\lvert W\rvert)`$ で完結する。

**(2)** $`(K_{\mathrm{COI}, 1} \setminus P) \cap (K_{\mathrm{COI}, 2} \setminus P) = \varnothing`$ は集合論的に $`K_{\mathrm{COI}, 1} \cap (K_{\mathrm{COI}, 2} \setminus P) = \varnothing`$ および $`K_{\mathrm{COI}, 2} \cap (K_{\mathrm{COI}, 1} \setminus P) = \varnothing`$ と同値である。よって (C1) より $`\mathrm{supp}(\tau_2) \subseteq K_{\mathrm{COI}, 2} \setminus P`$ は $`K_{\mathrm{COI}, 1}`$ 全体（したがって $`\mathrm{supp}(\tau_1)`$・$`\mathrm{supp}(\mathcal{L}_{\mathrm{active}, 1})`$・全 $`\mathrm{supp}(w_b)`$）と交わらず（逆も同様）、$`\tau_1 \circ \tau_2 = \tau_2 \circ \tau_1`$ かつ $`(\tau_1(\tau_2(x_t)))|_{K_{\mathrm{COI}, \nu}} = \tau_\nu(x_t)|_{K_{\mathrm{COI}, \nu}}`$（$`\nu \in \{1, 2\}`$）が成り立つ。

特に各 $`\ell \in \mathcal{L}_{\mathrm{active}, \nu}`$ で $`\delta_\ell(\tau_1(\tau_2(x_t))) = \delta_\ell(\tau_\nu(x_t)) \in \mathcal{K}_\ell`$ が保たれ（$`\ell \in \mathcal{L}_{\mathrm{active}, 1} \cap \mathcal{L}_{\mathrm{active}, 2}`$ では $`\mathrm{supp}(\ell) \subseteq P`$ 上で両値とも $`\delta_\ell(x_t)`$ に一致）、各活性バリア $`w_b^{(\nu)}`$（$`\mathrm{supp}(w_b^{(\nu)}) \subseteq K_{\mathrm{COI}, \nu}`$）も $`\mathrm{supp}(\tau_{3-\nu})`$ と交わらないため $`(w_b^{(\nu)})^\top \tau_1(\tau_2(x_t)) = (w_b^{(\nu)})^\top \tau_\nu(x_t) \ge \alpha_{0,b}^{(\nu)} q_b`$ かつ $`S_{\mathrm{tr}, \mathcal{L}_{\mathrm{active},1}\cup\mathcal{L}_{\mathrm{active},2}} w_b^{(\nu)} \ge 0`$ を保つ。

さらに $`\mathrm{supp}(\alpha_{t, 1}) \cap \mathrm{supp}(\alpha_{t, 2}) = \varnothing`$ かつ $`\mathrm{St}_K(\mathrm{supp}(\alpha_{t, \nu})) \subseteq K_{\mathrm{COI}, \nu}`$（閉部分表示 $`P`$ 上では $`d\alpha_{t, \nu}|_P = 0`$）より $`\tilde{\omega}_{1 \boxplus 2}|_{K_{\mathrm{COI}, 1} \cup K_{\mathrm{COI}, 2}} = d_{K_{\mathrm{COI}, 1} \cup K_{\mathrm{COI}, 2}}(\alpha_{t, 1} + \alpha_{t, 2})`$ が成立するため、(C1)〜(C4) の全条件が再求解ゼロで成立する。□

---

## 6. `Formal/SHIGURE/` への Lean 4 形式化設計と長期純粋数学未解決問題（v2 Horizon）

### 6.1 標準公理のみ（追加公理ゼロ）で閉じる `Part8`〜`Part12` 形式化設計

現行の `Formal/SHIGURE/`（`Part1`〜`Part6` および集約監査入口 [AxiomAudit.lean](../../Formal/SHIGURE/AxiomAudit.lean)）は、`Mathlib` の可換環・多項式環・局所化・双圏と site 上の降下基盤・1 次余接加群・Hensel 環などの上に、`Formal/SHIGURE/` 自身の中で商スタック・平方零拡大・Koszul 複体・単体的余接複体・Fitting イデアル・多変数 Hensel 系・整数行列の単模乗数付き Smith 標準形を構築し、Lean カーネルの標準公理（`propext`, `Classical.choice`, `Quot.sound`）のみで機械検証されている。

本ノート第2節〜第5節の定理群は、現時点では紙上証明（Lean 未形式化）であるが、一般の無限次元 $`\infty`$-トポスや非有界単体的可換環を未構成のまま仮定するのではなく、**有限または有界な代数的モデルの上で既存の `Mathlib` / `Formal/SHIGURE/` 構造と直接接続し、追加公理ゼロ（`#shigure_assert_standard_axioms_only` 適合）の標準公理のみで形式化できる**ように設計されている。既存の `Part1`〜`Part6` 監査ファイルは一切変更せず、`Part7` は現行数学本文 第VII部（第22〜24章）用の v1 形式化枠として予約したまま、[AAT / Lean 編集ガイドライン](../aat/guideline.md) に従って `Part8`〜`Part12` を新設する。この `Part8`〜`Part12` は [n1023 §5.1](n1023_shigure_v2_and_archsig_v0_7_0_design.md) の第VIII〜XII部構想に対応しつつ Lean の import 依存順に沿って整理したものであり、定理2.7(2) の Gram／Arakelov 評価は `Part8` に、第4節の層・コホモロジー定理群（命題4.2b・定理4.2・定理4.3(3)・定理4.6(2)）は `Part10` に集約し、`Part12` は 5 段 GAT 検証カーネル $`\mathbb{G}_{\mathrm{PCC}}`$ の独立モジュールとしている。

| 新設モジュール系統 | 対応する本ノートの定理群 | 既存 `Mathlib` / `Formal/SHIGURE/` 基盤と新規定義する代数モデル（追加公理ゼロの還元先） |
| --- | --- | --- |
| **`Part8`**<br>（Ariadne-$`\infty`$ ＆ 非可換表現） | 命題2.2・定理2.3・定理2.4・定理2.5<br>定理2.6・定理2.7・定理2.8<br>命題5.2b・定理5.2c | ・既存 `CochainComplex` 上に新設するアフィン Maurer–Cartan 単体的集合 `MC_•` と明示的ホーン充填子による Kan ファイブレーション証明（定理2.3）<br>・新設する Whitehead 交叉加群構造体 `CrossedModule`（`(CM1)`・Peiffer `(CM2)`）上の右交叉輸送と中心相対 $`H^3`$ $`k`$-不変量・二面体巡回シフト半直積 $`(D_4)^M \rtimes (\mathbb{Z}/M\mathbb{Z})`$ 分離例（定理2.4, 定理2.5(3)）<br>・有限次元線形複体のオイラー標数と既存 `Part6IntegerSmithNormalForm`＋既存 `ZMod p` 素数還元による $`+r_{\mathrm{tor}}`$ 増加・Gram 小行列式評価（定理2.5–2.7）<br>・無平方単項式イデアル商環 $`R[\varepsilon_1,\dots,\varepsilon_k]/(\varepsilon_i^2)`$ 上の非順序分割 $`\Pi_{\ge 2}([k])`$ にわたる交差偏極和・最高次単項核 $`I_{\mathrm{top}}^{(k)}`$ と $`C_2`$-Tate コホモロジー（定理2.8）<br>・箙表現の線形部分空間束上の King $`\theta`$-安定性・$`\mathbb{Z}_{\max}`$-残余商行列・標準 $`m`$ 進アフィン配置の単射性（命題5.2b, 定理5.2c） |
| **`Part9`**<br>（対数モノイド・有理 SOS・2 プレイヤーゲーム） | 定理5.1b・反例5.1c<br>定理5.1d・反例5.1e<br>定理5.3b | ・既存 `MvPolynomial (Fin n) ℤ` の単項式素イデアル不変性・有理 Farkas 双対・有限半順序の順序イデアル昇鎖上の有向カット幅（定理5.1b）<br>・既存 `DualNumber ℚ` 上に新設する辞書式平方非負順序インスタンスと、既存 `Matrix` / `Matrix.diagonal` 上の単位下三角二次形式の平方和展開恒等式・Noether 代数イデアル昇鎖の `1 ∈ I` 二分法（定理5.1d）<br>・自由基底展開によるアフィン Weil 制限イデアル構成と交互後退作用素の昇鎖停止（定理5.3b） |
| **`Part10`**<br>（Janus 開閉双対・情報流・シフト臨界） | 定理4.1・命題4.2b・定理4.2<br>定理4.3・定理4.4<br>命題4.5・定理4.6・定理5.3a | ・既存 `Sheaf` / `Presheaf`（有限 site／Alexandrov 前順序）上の開延長 $`j_!`$・順像 $`\mathbf{R}j_*`$・極小セパレータ茎局在と対 $`(W, \Sigma_\partial)`$ の普遍係数分裂（定理4.1, 定理4.2）<br>・群層の核ファイバー列上の Čech 1-コサイクル接続写像 $`\partial_{\mathrm{leak}}`$, 既存 `GaloisField` $`\mathbb{F}_{2^d}/\mathbb{F}_2`$ 上の Vandermonde 可逆性, 有限確率空間上の独立等式 $`I(S_{\mathrm{ext}};\mathrm{Synd}) = 0`$（定理4.3）<br>・2 項 Koszul 複体と `R[ε]/(ε³)` Hasse–Schmidt 展開 $`Q_\omega`$・既存 `Part4Fitting` 連携の代表的な 4 類型の特徴づけと可解要求空間階数公式（定理4.4）<br>・`k[t,z]/(tz)` 局所化での $`\Omega^1`$ 自由化反例（命題4.5）と 2 項導来余接ファイバー $`\ker(J_z(y)^\top)`$・アーベル圏 2 段短完全列の 3 分類（定理4.6）<br>・可縮な内部分割森の弱連結成分縮約と有限基底項有向非巡回グラフ上の合同閉包（定理5.3a） |
| **`Part11`**<br>（Daedalus 二重圏進化・導来ブローアップ） | 命題3.1・定理3.2・定理3.3・定理3.4<br>命題3.5・定理3.6・定理3.7・定理3.8 | ・新設する印付き二重圏構造体 `MarkedDoubleCat` 上の 2-単体充填子 $`\sigma_{f,g}`$ と 3-単体 4 因子結合コサイクル等式・有理二次最小化閉形式と $`(a, b) \to (0, 0)`$ 極限・傾いた計量 $`Q_{\mathrm{tilt}}`$ 構成（定理3.2–3.4）<br>・`ℤ[x,y]/(2x - y²)` のブローアップファイバー次元計算（命題3.5）と射影空間／Grassmann 標準束上の不能証拠の最小横断数 $`p \to 1`$ 減少・最小回数 $`K^*`$（定理3.6）<br>・単模消去部分表示の費用不変性・Hamming 距離 $`m+1`$ の一時接続下界・連結グラフ余微分の Mayer–Vietoris 次元公式・3 項接複体三角の上界不等式 $`\Delta E + \Delta G \le k`$（定理3.7, 定理3.8） |
| **`Part12`**<br>（変更証明書 GAT $`\mathbb{G}_{\mathrm{PCC}}`$） | 定義5.3c・定理5.3d | ・新設する 5 段依存誘導型 `Ctx → LawSpec → Change → Witness → Cert` と決定可能検証関数 `verifyKern : ... → Bool` の健全性定理および非交差直和合成 `boxplus` の検証保存定理（定理5.3d） |

---

### 6.2 長期の純粋数学的未解決問題（SHIGURE v2 Horizon：問題6.1〜6.5）

SHIGURE v1 が第6・11・12・20・21・24章に 6 つの未解決問題を掲げて本研究（SHIGURE v2）の駆動力となったのと同様に、本ノートで確立した定理群のさらに先にある**長期の純粋数学的未解決問題**を 5 つ定式化して記録する。

1. **問題6.1（非有界 $`\mathrm{Ani}(\mathrm{CAlg}_{\mathbb{Z}})`$ 上の大域分割 Lie 変形理論と大域閉 $`(-1)`$-シフト 2-形式の `Lean 4` 形式化）**：
   定理2.6・定理2.8・定理4.4は有限段の穿孔立方体平方零塔と 2 項 Koszul モデル上で除算を含まずに閉じたが、任意の混合標数基底上の非有界導来 Artin $`n`$-スタック $`\mathcal{M}`$ 全体に対して、Brantner–Mathew 分割冪 Lie モナドによる無限小変形空間の分類と PTVV 大域閉 $`(-1)`$-シフト 2-形式 $`\omega_{\mathrm{PTVV}} \in \mathcal{A}^{2, \mathrm{cl}}(\mathcal{M}, -1)`$ のホモトピー整合データを `Formal/SHIGURE/` 内で完全構成せよ。
2. **問題6.2（仕様基底上のエタール超局所特異台 $`SS(\mathcal{F}) \subset T^*\mathcal{L}`$ と消滅サイクル層 $`\mathbf{R}\Phi_{\mathcal{W}}`$ による大域分岐理論）**：
   定理3.3・定理4.4は点 $`(t_0, z_0)`$ 近傍の Fitting 余核変化と Hasse–Schmidt 二次形式 $`Q_\omega`$ を決定した。これを仕様空間 $`\mathcal{L}`$ 大域へ広げ、Beilinson（2016）・斎藤猛（2017）の混合標数エタール超局所特異台 $`SS(\mathbf{R}\pi_*\underline{\mathbb{Z}/\ell\mathbb{Z}}) \subset T^*\mathcal{L}`$ およびラグランジュ関数 $`\mathcal{W}`$ の消滅サイクル複体 $`\mathbf{R}\Phi_{\mathcal{W}}`$ によって、仕様進化が特異軌跡を横断する際に生じる修復ホモトピー型の変化（Picard–Lefschetz モノドロミー）を大域的に分類せよ。
3. **問題6.3（算術曲面 $`\overline{\mathrm{Spec}\,\mathbb{Z}}`$ 上の高次 Arakelov 交差理論と局所大域原理の Tate–Shafarevich 障害群）**：
   定理2.7(2) は線形ヤコビ格子の離散 Arakelov 高さの二側評価を与えた。非線形多項式 Law 系が定める $`\overline{\mathrm{Spec}\,\mathbb{Z}}`$ 上の算術導来スキームにおいて、各素数 $`p`$-進整数環 $`\mathbb{Z}_p`$（または $`\mathbb{Q}_p`$）および実数無限素点 $`\mathbb{R}`$ のすべてで局所修復が存在するにもかかわらず大域整数修復 $`\mathbb{Z}`$ が存在しない「局所大域原理の不成立」を分類する**算術修復 Tate–Shafarevich 障害群**を構成し、高次 Arakelov Faltings 高さと最小ビット幅の漸近公式を確立せよ。
4. **問題6.4（非可換表現スタック上の導来安定性条件と普遍モチーフ実現関手）**：
   命題5.2bの King $`\theta`$-安定性と定理2.5・定理2.7のホモトピー・ねじれ不変量を統合し、Bridgeland 安定性多様体 $`\mathrm{Stab}(\mathbf{D}^b(\mathcal{A}))`$ 上の壁越え（wall-crossing）として表現モジュライの相転移を記述せよ。また閉部分表示の貼り合わせと導来ブローアップに関して加法的な普遍モチーフ不変量（Grothendieck 環 $`K_0(\mathrm{dSt}_{\mathbb{Z}})`$ への普遍オイラー実現）を決定せよ。
5. **問題6.5（高次単体上の $`(\infty, 2)`$-Lax コヒーレンス・一様多項式語長の明示次数評価・ガード付き系の抽象精錬の停止条件）**：
   定理3.2は 2-単体曲率と 3-単体離散 Bianchi 恒等式までを明示した。任意次元 $`m \ge 4`$ の単体に対する印付き $`(\infty, 2)`$-Lax 関手の全コヒーレンス高次セルを構成的に記述するとともに、問題24.8 前半（定理24.3 の全域多項式操作一様語長に対する変数数・次数による明示的数量評価）および定理5.1d(1) の第 (ii) 階層と第 (iii) 階層の間で反例誘導抽象精錬（CEGAR）が有限段停止するためのシャープな代数的十分条件を決定せよ。

---

## 7. 現行数学本文の未解決問題解決台帳・実証ノート対応辞書・参照

### 7.1 現行数学本文（第1〜24章・付録C）の未解決問題に対する解決台帳

| 現行数学本文の未解決問題・既存結果 | 従来の到達範囲と残されていた課題 | 本ノートにおける解決定理・証明範囲と残る未解決範囲 |
| --- | --- | --- |
| **問題6.11 課題 (2) 後半**<br>（第6章 6.5節：一般の実現族の表示条件） | Zariski 位相上の複製余代数実現と $`\mathrm{Sym}`$ 商（定理6.5, 6.7, 6.10）まで。台プロファイルが変わる族の層化・スタック表現比較（課題 (2) 前半）および局所分裂な複製対象の fppf スタック拡張・ねじれ実現（課題 (2) 後半）が未構成。 | **定理4.3(2)**（課題 (2) 後半の標数 $`2`$ 有限エタールねじれ実現を構成）：$`B = \mathrm{Spec}\,\mathbb{F}_2`$ 上の $`m \ge 3,\ 2 \le t \le m - 1`$ 線形閾値分散に対する Zariski 位相での不可能性を証明し、有限エタール被覆 $`\mathrm{Spec}\,\mathbb{F}_{2^d} \to \mathrm{Spec}\,\mathbb{F}_2`$（$`2^d > m`$）上の Weil 制限ブロック構成と正規基底軌道上のガロアエタールねじれ降下（$`H^1_{\text{ét}}(B, S_m)`$）を構成（台プロファイル変動族および一般底上の fppf スタック表現条件全体は未解決）。 |
| **問題11.19**<br>（第11章 11.9節：射影の核が可換でない修復） | 射影の核がアーベル群かつ $`1`$-切断 groupoid の範囲相対修復まで。非可換な核および非線形な原始操作における範囲相対修復全体の生成と内部置換・値更新に沿う比較が未解決。 | **定理2.3・定理2.4・定理2.8**（交叉加群 2-groupoid と穿孔 $`k`$-立方体ジェットの範囲で解決）：候補閉包 $`\overline{\mathsf{E}}`$ 上の印付き Kan 引き戻し（定理2.3）、Whitehead 交叉加群束上の非可換 Peiffer 2-アリアドネ（定理2.4）、および穿孔 $`k`$-立方体平方零塔上の非線形 $`k`$ 重偏極干渉類 $`\mathfrak{o}_k`$（定理2.8）を構成（一般の非線形原始操作における内部置換・値更新に沿う比較全体は未解決）。 |
| **問題12.12**<br>（第12章 12.6節：一般の非線形・非可換な持ち上げ比較） | 可換 Čech 比較（定理12.6・定理12.16）および非可換重なり同型の 1-コサイクル整合（12.9節 命題12.18）まで。高次持ち上げ障害の比較、単一可換コホモロジーへの帰着条件、および巡回操作適用族を越える SAGA 完全性が未解決。 | **定理2.4(2)–(3)・定理2.8**（交叉加群の可換帰着条件と $`k \ge 3`$ 多重平方零障害を解決）：交叉加群モデルにおいて Peiffer 不整合 $`\mathcal{O}_g^h(\eta)`$ が中心核 $`\Pi_2 = \ker\partial \subseteq Z(H)`$ に属して線形 Postnikov $`k`$-不変量 $`\mathfrak{k}_{2,S}([h]) \in H^3_{S_2}(K, P; \Pi_2^h)`$ を定めることを示し、全射中心拡大かつ $`S_2 = \mathsf{E}_2`$ の下で単一可換類 $`\mathfrak{k}_{2,\mathsf{E}_2}([1]) = 0`$ へ無損失帰着（巡回操作適用族を越える定理12.6 の二つの完全性自体は未解決）。 |
| **構成20.8–例20.10・20.10節の空間拡張 ＆ 問題20.12 への接続**<br>（第20章 20.5節・20.10節） | 有理線形系の単一安全商（構成20.8–例20.10）と共有座標読取り（20.10節）まで。多重焦点と $`\mathbb{Z}`$-ねじれを保つ空間縮約双対、および解の族 $`p: \mathcal{F} \to \mathcal{U}`$ における共通候補・自然切断・指定位相の正則切断の存在条件（問題20.12 の 3 課題）が未解決。 | **命題4.2b・定理4.2**（20.5節・20.10節の空間拡張）および **定理3.4・定理4.3(2)**（問題20.12 課題 (2)(3) の具体構成）：$`C_3`$ 上で頂点数を真に減らす焦点普遍な粗視化の不可能性（命題4.2b）と Alexandrov Recollement による $`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ 双対・$`H^2(W, \Sigma_\partial)_{\mathrm{tors}}`$ による全深さ SNF 合同復元（定理4.2）を確立し、あわせて $`\mathbb{Z}`$ 上の有効セパレータ一意整数切断条件（定理3.4）と標数 $`2`$ 有限エタールねじれ切断（定理4.3(2)）を構成（一般の解族 $`p: \mathcal{F} \to \mathcal{U}`$ における問題20.12 の 3 条件の完全特徴づけは未解決）。 |
| **問題21.10（存在判定の最適問い合わせ数）**<br>（第21章 21.5節：一般の解の族における必要情報） | 体上の 1-切断 3 項保存則（21.9節 定理21.17）と $`\mathbb{Z}`$-SNF 観測十分性（21.11–21.12節 定理21.25）まで。高次ホモトピー・導来特異点・適応的巡回群問い合わせにおける存在判定下界および一般非線形族の解・同型類・正則切断出力の最適問い合わせ数が未解決。 | **定理2.5・定理2.6・定理2.7(1)**（高次 Dold–Kan・導来接・$`\mathbb{Z}`$-格子上の**存在可否判定**の最適問い合わせ数 $`m_{\mathrm{dec}}`$ と 2 段適応上界を解決）：Postnikov $`(n+2)`$ 項ホモトピー・問い合わせ保存則（$`\Delta\dim\pi_0 < 0`$ の逆転と 2 段適応分離を含む、定理2.5）、導来余接特異点の $`+r_S`$ 補償則（定理2.6）、および任意の巡回群値適応決定木に対する厳密下界 $`m_{\mathrm{dec},\mathbb{Z}}^{\mathrm{der}} = m_{\mathrm{dec},\mathbb{Q}}^{\mathrm{der}} + r_{\mathrm{tor}}`$（定理2.7(1)）を確立（一般非線形族における解・同型類・全解 groupoid・正則切断そのものの出力最適問い合わせ数は未解決）。 |
| **問題24.8 後半**<br>（第24章 24.6節） | 等式多項式系のイデアル昇鎖（定理24.4）と双対数保持（例24.6）まで。有限制御・不等式ガード・非負資源制約下の冪零保持検証と決定可能性階層が未解決（前半の明示語長評価は本ノート §6.2 の問題6.5 へ接続）。 | **定理5.1b・定理5.1d**：対数モノイドスキーム $`\mathrm{Spec}\,\mathbb{Z}[\mathbb{N}^n]`$ 上のサイフォンと不変座標閉部分スキームの全単射・Farkas バリア・有向順序制約下のカット幅 $`k^* = b_w^{\mathrm{dir}}`$（定理5.1b）、および順序双対数環 $`\mathbb{Q}[\varepsilon]/(\varepsilon^2)`$ の冪零ジェットを保つ構文的有理 $`LDL^\top`$ SOS 3 階層分類と任意の Noether 環上の 2 段単位イデアル $`\mathrm{AG}\,\mathrm{EF}`$ 二分法（定理5.1d）により解決。 |
| **付録C 例C.8 の精密化**<br>（付録C C.6節） | 三角形余微分 $`d^0`$ に対し全域非零固有値積 $`g_1 = 9`$ による分母上界（実際の既約分母は $`3`$）を与えていた。 | **定理2.7(2)**：最大階数行部分行列の Gram 最高単因子に基づく整除列 $`e_S(b) \mid q_{\mathrm{den}}(\hat{u}) \mid d_{\gcd}(J) \mid g_{S,1}`$ および $`q_{\mathrm{den}}(\hat{u}) \mid D_{\mathrm{Gram}}(J) \le g_{S,1}`$ への精密化により、三角形 $`d^0`$ で $`d_{\gcd}(d^0) = D_{\mathrm{Gram}}(d^0) = 3`$（既約分母 $`3`$ と厳密一致、$`g_1 = 9`$ から改善）を達成。 |

---

### 7.2 全体構想ノート（`n1023`）および実証・逆輸入・自己解剖ノート（`n1024`〜`n1026`）との対応辞書

第1節〜第5節の純粋数学的対象が、[n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) のシステム設計および [n1024](n1024_archsig_v0_6_0_oss_empirical_insights.md)・[n1025](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)・[n1026](n1026_archsig_v0_6_0_technical_debt_first_principles.md) の実測現象とどのように 1 対 1 に対応するかを以下に記録する。

| 本ノートの純粋数学定理 | `n1023`（ArchSig v0.7.0 設計機構）での対応物 | `n1024`〜`n1026` の実測・実験における対応現象 |
| --- | --- | --- |
| **命題2.2・定理2.3**<br>候補閉包上の印付き Kan 引き戻し | 印付き平衡 Nice 木 Schur 補元による `< 1 ms` 消去ゼロ更新と全 $`2^{\lvert\mathsf{E}\rvert}`$ 変更範囲一括列挙 | SHIGURE 論文 §7.5 の 64 部分局所消去 `4.8 倍` 逆転の解消、8 個の不能証拠からの 64 変更範囲再求解ゼロ復元 |
| **定理2.4 & 例2.4a**<br>非可換 Peiffer 2-アリアドネ | 非可換プロトコル・権限委譲・ミドルウェア順序の 2-アダプタ修復合成 | OpenFGA 認可グラフと Medusa 割引・税計算の非可換合成（`n1024`） |
| **定理2.5–2.7 & 例2.7a**<br>Postnikov・導来余接・SNF $`+r_{\mathrm{tor}}`$ 増加 | `plan-obs` 最小焦点問い合わせ生成と `solve --optimize` の整数丸め・オーバーフロー限界ビット幅算出 | RQ `12,364` 行中 `52` 行（`0.42%`）焦点読解での 2 欠陥特定（`n1024`）、丸め累積と整数ビット幅（`n1026`） |
| **定理2.8 & 例2.8a**<br>穿孔 $`k`$-立方体 $`\mathfrak{o}_k`$ と $`C_2`$ Tate ねじれ | `compose --merge` における 3 者以上並列 PR の高次意味干渉検出と対称性保存修復 | $`\mathbb{F}_7^5`$ 自己双対回文系における 6 解 2 連結成分 $`\mathcal{C}_\pm`$ 分裂と距離 $`L-1=4`$ の一斉変更（`n1025`）、Axum PR `#3926` 非対称欠陥（`n1024`） |
| **命題3.1〜定理3.4 & 例3.2b**<br>印付き二重圏・離散 Bianchi・有理曲率・観測同値 $`R_{\mathrm{obs}}`$ | 仕様曲率診断（ブランチ順序手戻りと撤去後ヒステリシス予測）、`compose --migrate` の観測同値 $`R_{\mathrm{obs}}`$ に基づく切り戻し容量、無調整並列マージ成立条件判定 | 施策 100% 撤去後に残るヒステリシス負債とブランチ順序コスト差（`n1026` §2） |
| **命題3.5〜定理3.8 & 例3.8a**<br>Kempf 解消 $`K^*`$・単模分離の費用不変性・導来ファイバー積・$`\Delta E+\Delta G\le k`$ | 中間インターフェース導入と損益分岐 PR 回数 $`K^*`$, 単模分離された葉モジュールの改修除外、過剰なラッパー検知（`diff --abstraction-roi`） | `tools/archsig` 自己解剖における $`7 \times 10 \to 7 + 10`$ ハブ化（導入費用 `28` 辺、$`K^*_{\mathrm{rat}} = 112/23 \implies K^* = 5`$ 機能目で回収、`n1026` §3） |
| **定理4.1 & 反例4.1c**<br>観測・未観測の開閉 Recollement と三値判定の単調性 | 段階的な Law 導入（`established` / `refuted` / `undetermined`）と `complete` 網羅宣言ゲート `UnifiedSoundnessGate` | OpenFGA / Medusa 部分観測からの段階的 Law 追加と `when` 空該当自明化の防止（`n1024`, `n1026`） |
| **命題4.2b・定理4.2 & 反例4.2c**<br>$`\mathcal{Q}^*_F \leftrightarrow \mathcal{C}^*_T`$ と $`H^2`$-ねじれ SNF 合同 | 人間向け焦点平面商 `compose --quotient` と並列 AI 向け最小セパレータ文脈スライス `compose --context` | 20 並列エージェント分割時の外部整数偶奇・剰余整合の無損失伝達（`n1023` §3.3） |
| **定理4.3 & 例4.3c**<br>出力・変位保存核 $`\mathscr{N}_\ell`$・有限エタール分散・統計的独立な原因特定 | 複数 API／ログ集約漏洩監査 `verify --info-flow`、相関 AI スウォームの `triage` における独立な決定論的検証器 $`\mathfrak{M}^*`$、非公開情報を漏らさない原因特定 | 個別マスク済み出力の突合漏洩（`n1023` §2.2 III・§3.5 ⑥, `n1024` §3.2）、OpenFGA における複数 LLM 読解の競合解決（`n1024`） |
| **定理4.4〜定理4.6 & 反例4.4c**<br>Hasse–Schmidt $`Q_\omega`$ 4 類型特徴づけ・$`H^{-1}(\mathbf{L}\iota_y^*\mathbb{L})`$・2 段短完全列 | 多層防御と定数アサーション硬直化の識別、退化したモック（$`\Delta s_{\mathrm{deg}}(y) > 0`$）／例外握り潰し・ラッパー隠蔽を検出する `diff --audit-patch` | テスト全通過の退化パッチとゼロ乗算モック退化の検出（`n1023` §3.5, `n1026`） |
| **定理5.1b・定理5.1d**<br>対数モノイドのサイフォン・最小初期資源数 $`k^*`$・構文的有理 $`LDL^\top`$ SOS | `verify --siphons` / `solve --siphon-safe`、有向 `after` 順序イデアル上の最小一時ブリッジ数 $`k^*`$、`verify --all-words --reach-forever` | HashiCorp Raft クォーラム枯渇防止（`n1024`）、化学反応ネットワーク触媒不足による停止（`n1025`）、自己解剖 6-PR 無退行移行の 13 bridge-PR 計画（`n1026`） |
| **命題5.2b・定理5.2c & 例5.2d**<br>King 安定性・トロピカル Hankel・アフィン変換列 $`m=n`$ 相転移 | 単方向レイヤ結合の崩壊検知、タイムアウト・バックプレッシャ系の最小トレース復元、最小入力総和 $`1+\binom{n}{2}`$ の順序逆転・割り込み検出テスト生成 | Hono ミドルウェアチェーンと RQ 非同期リトライ競合の単一出力による識別（`n1024`, `n1025`） |
| **定理5.3a・定理5.3b・定理5.3d**<br>$`\mathrm{Idem}(W^{-1}\mathcal{C})`$・Weil 制限 $`\mathcal{A}_{\min}`$・5 段 GAT $`\mathbb{G}_{\mathrm{PCC}}`$ | LLM 読解の 1 対 2 分割揺れ正規化、外部依存の最弱環境受入 contract 導出、線形時間検算の変更証明書 `.pcc`（`GeometricWitnessIR`）と並列 PR 合成 $`\boxplus`$ | OpenFGA 関数分割粒度揺れの吸収（`n1024`）、未変更領域無走査の数ミリ秒 CI ゲート（`n1023` §3.5） |

---

## 参照

### リポジトリ内の理論本文・関連ノート
- [代数幾何的 AAT / SHIGURE 数学本文（第I〜VII部：第1〜24章・付録A–E）](../aat/algebraic_geometric_theory/README.md)
  - [第11章 固定部分と変更範囲に相対的な修復の全体――アリアドネ](../aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)
  - [第21章 修復と観測](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)
  - [付録C 関係・分解・逆極限・整数障害](../aat/algebraic_geometric_theory/appendix_c_homological_constructions.md)
- [AAT / Lean 編集ガイドライン](../aat/guideline.md) / [SHIGURE カーネル公理監査入口 `Formal/SHIGURE/AxiomAudit.lean`](../../Formal/SHIGURE/AxiomAudit.lean)
- [n1019: SHIGURE 表現可能性設計](n1019_shigure_representability_design.md) / [n1020: SHIGURE 多項式特殊化](n1020_shigure_polynomial_specializations.md)
- [n1023: SHIGURE v2 と ArchSig v0.7.0 構想ノート](n1023_shigure_v2_and_archsig_v0_7_0_design.md)
- [n1024: リリース版 ArchSig v0.6.0 による 6 大 OSS 横断実測と SHIGURE v2 / ArchSig v0.7.0 への洞察](n1024_archsig_v0_6_0_oss_empirical_insights.md)
- [n1025: リリース版 ArchSig v0.6.0 による 6 領域の異分野自由実験とソフトウェア工学への逆輸入](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)
- [n1026: リリース版 ArchSig v0.6.0 による「技術的負債」の第一原理実測と `tools/archsig` 自己解剖](n1026_archsig_v0_6_0_technical_debt_first_principles.md)

### 公開済み論文・外部数学文献
- Hiroyuki Nakahata, *SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry*, [arXiv:2612.22869](https://arxiv.org/abs/2612.22869), December 2026（リポジトリ原稿: [outreach/paper/shigure](../../outreach/paper/shigure/README.md)）
- Hiroyuki Nakahata, *Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction*, [arXiv:2609.27638](https://arxiv.org/abs/2609.27638), September 2026（リポジトリ原稿: [outreach/paper/rising-sea](../../outreach/paper/rising-sea/README.md)）
- Hiroyuki Nakahata, *SAGA: A Comparison Theorem for Local-to-Global Software Architecture*, [arXiv:2608.21458](https://arxiv.org/abs/2608.21458), August 2026（リポジトリ原稿: [outreach/paper/saga](../../outreach/paper/saga/README.md)）
- Jacob Lurie, *Higher Topos Theory* (Annals of Mathematics Studies 170, Princeton University Press, 2009); *Higher Algebra* (2017); *Spectral Algebraic Geometry* (2018).
- Bertrand Toën and Gabriele Vezzosi, *Homotopical Algebraic Geometry II: Geometric Stacks and Applications*, Mem. Amer. Math. Soc. 193 (2008).
- Tony Pantev, Bertrand Toën, Michel Vaquié, and Gabriele Vezzosi, *Shifted Symplectic Structures*, Publ. Math. Inst. Hautes Études Sci. 117 (2013), 271–328.
- Lukas Brantner and Akhil Mathew, *Deformation Theory and Partition Lie Algebras*, [arXiv:1904.07352](https://arxiv.org/abs/1904.07352) (2019).
- Adeel A. Khan and David Rydh, *Virtual Cartier Divisors and Blow-ups*, [arXiv:1802.05702](https://arxiv.org/abs/1802.05702) (2018); George Kempf, *On the Geometry of a Theorem of Riemann*, Ann. of Math. 98 (1973), 178–185.
- Jean Giraud, *Cohomologie non abélienne*, Grundlehren der mathematischen Wissenschaften 179, Springer (1971); J. H. C. Whitehead, *Combinatorial Homotopy II*, Bull. Amer. Math. Soc. 55 (1949), 453–496.
- Barrett O'Neill, *The Fundamental Equations of a Submersion*, Michigan Math. J. 13 (1966), 459–469; A. D. King, *Moduli of Representations of Finite Dimensional Algebras*, Quart. J. Math. Oxford 45 (1994), 515–530; John Cartmell, *Generalised Algebraic Theories and Contextual Categories*, Annals of Pure and Applied Logic 32 (1986), 209–243.
