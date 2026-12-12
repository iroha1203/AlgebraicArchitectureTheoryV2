---
layout: archsig.njk
lang: ja
navSection: why
docsLayout: false
title: "Why ArchSig? — 設計を勘で守る時代は終わりだ"
description: "AI がコードを書く速度は人間の読解速度を超えた。静的解析・LLM 単体レビュー・独立形式モデルの三重苦を ArchSig と SHIGURE エンジンがどう打ち破るか。"
order: 251
llmsLabel: "Why ArchSig (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">MANIFESTO // WHY ARCHSIG</span>
      <span class="coord">ソフトウェアアーキテクチャの計算工学</span>
      <span class="coord">POWERED BY SHIGURE ENGINE</span>
    </div>
    <h1 class="arch-display arch-display-ja">AI がコードを書く速度は、人間の読解速度を超えた。<br><span class="arch-accent">設計を勘で守る時代は終わりだ。</span></h1>
    <p class="arch-manifesto-sub">
      開発のボトルネックは <em>「どう書くか」</em> から <em>「守りたい性質を壊していないか確かめること」</em> へ完全に移りました。
      人間がすべての差分を精読するのは限界であり、整合性の判定まで LLM の推測に丸投げしても見落としは止まりません。
      <strong>ArchSig</strong> は「意味読解」と「厳密な代数計算」を分離し、ソフトウェアアーキテクチャそのものを計算可能な対象へ引き上げます。
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="../architecture/">Unified DSL と SHIGURE エンジンを見る →</a>
      <a class="btn btn-arch-ghost" href="../quickstart/">15 分クイックスタート</a>
      <a class="btn btn-arch-ghost" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} をダウンロード ↗</a>
    </div>
    <div class="arch-stat-row">
      <div class="arch-stat">
        <span class="arch-stat-val">0</span>
        <span class="arch-stat-label">外部ランタイム不要・単体 Rust バイナリ</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">7</span>
        <span class="arch-stat-label">Unified DSL の直交 Law プリミティブ</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">3 値判定</span>
        <span class="arch-stat-label">established / refuted / undetermined</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">PRD 1 枚</span>
        <span class="arch-stat-label">同梱 6 SKILL で今日から気軽に開始</span>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">DIAGNOSIS // SEC. 01 — 既存手法の三重苦</span>
        <h2>なぜ AI 開発が加速すると、既存の守りが破綻するのか。</h2>
      </div>
      <span class="coord">構文 ≠ 意味 ≠ 厳密計算</span>
    </div>
    <div class="trilemma-grid">
      <div class="trilemma-card">
        <span class="trilemma-tag">01 // 静的解析・Linter・型チェッカ</span>
        <h3>構文と型しか見えず、業務意図が届かない。</h3>
        <p>コンパイラや Linter は構文・型・依存グラフを高速に抽出できますが、複数サービスにまたがる保存則やドメイン不変条件、並行 PR 間の暗黙の衝突までは表現できません。</p>
        <div class="trilemma-limit">限界: 局所的な構文解析にとどまり、修復探索や複数 PR 合流の計算はできない。</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">02 // LLM 単体のコードレビュー</span>
        <h3>意味は読めるが、検証は「確率的な推測」。</h3>
        <p>LLM は多言語コードベースから業務仕様や設計意図を読み解く力に長けていますが、不変条件の判定や並列 PR の競合チェックまで確率的生成に任せると、エッジケースの見落としや根拠のない「問題なし」を防げません。</p>
        <div class="trilemma-limit">限界: 決定論的な再現性がなく、直せない理由（障害）を厳密に特定できない。</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">03 // 独立した形式モデル（TLA+ / Alloy 等）</span>
        <h3>初日は厳密でも、スプリントを重ねるとコードと乖離する。</h3>
        <p>独立した形式仕様や案件ごとの定理証明は強力ですが、コードとは別管理のモデルを手で保守し続けるコストが高く、実コードの更新とともに静かに陳腐化しがちです。</p>
        <div class="trilemma-limit">限界: 実コードとのモデル乖離（ドリフト）。日々の PR ループへ組み込みにくい。</div>
      </div>
    </div>
    <div class="trilemma-break">
      <div>
        <span class="coord" style="color:var(--seiji-bright);">BREAKTHROUGH // 読解と計算の完全分業</span>
        <h3>ArchSig は三重苦を打ち破る：意味読解を観測へ、整合計算を SHIGURE エンジンへ。</h3>
        <p>静的解析（<code>static_analysis</code>）と 6 本の同梱 AI SKILL（<code>llm_candidate</code>）に実コードの読解を任せ、1 始まり行範囲と <code>archsig.lock</code> で実ソースコード（SSOT）に固定。その観測事実と Law を <strong>Rust 製 SHIGURE エンジン</strong>へ渡し、検証・障害診断・最小修復探索・複数 PR 合流を決定論的に計算します。</p>
      </div>
      <div class="trilemma-split-box">
<span class="tok-muted">// 読解レイヤ（着脱可能・言語固有）</span>
静的解析 ＋ 同梱 AI SKILL 6 本 ──▶ <span class="tok-type">*.archmap</span> ＋ <span class="tok-str">archsig.lock</span>

<span class="tok-muted">// 計算核（決定論的 Rust バイナリ）</span>
<span class="tok-type">*.atoms</span> ＋ <span class="tok-type">*.law</span> ＋ <span class="tok-type">*.archmap</span> ──▶ <span class="tok-kw">SHIGURE エンジン</span>
  ├── <span class="tok-type">verify</span>   （3 値判定＋検算可能な evidence）
  ├── <span class="tok-type">solve</span>    （最小修復候補と不能原因の障害診断）
  ├── <span class="tok-type">compose</span>  （複数 PR 同時マージ・段階移行）
  └── <span class="tok-type">plan-obs</span> （結論確定に必要な最小追加観測）
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">ESSENCE // SEC. 02 — 各技術の本質的な違い</span>
        <h2 style="color:#f4f7fa;">○／× のチェッカーを超えて、アーキテクチャを「計算可能」にする。</h2>
      </div>
      <span class="coord">建築に構造力学があるように</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:20px;">
      建築に構造力学があり、制御工学に制御理論があるように、ソフトウェアアーキテクチャにも設計対象を直接計算するための数学があります。AAT がその数学を築き、SHIGURE エンジンが実行可能にし、ArchSig が開発現場へ届けます。
    </p>
    <div class="arch-essence-grid">
      <div class="arch-essence-card">
        <span class="coord">静的解析</span>
        <strong>解析可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">ソースコードの構文・型・依存グラフを機械的に解析可能にする。</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">形式手法（TLA+ / Alloy）</span>
        <strong>検証可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">形式モデルの状態遷移や並行性質を網羅的に検証可能にする。</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">Lean 定理証明</span>
        <strong>証明可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">数学的命題の正当性を証明カーネル上で厳密に証明可能にする。</p>
      </div>
      <div class="arch-essence-card is-archsig">
        <span class="coord" style="color:var(--seiji-bright);">SHIGURE エンジン（ArchSig）</span>
        <strong>計算可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#c8dae9;">修復・合流・障害・追加観測まで、アーキテクチャそのものを直接計算可能にする。</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">MATRIX // SEC. 03 — 4 手法の直接比較</span>
        <h2>同じ問題（複数 AI エージェントによる並行仕様変更）で比べる。</h2>
      </div>
      <span class="coord">SOURCE: WHY_ARCHSIG.JP.MD</span>
    </div>
    <div class="arch-compare-wrap">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>比較軸</th>
            <th>静的解析</th>
            <th>形式手法（TLA+ / Alloy）</th>
            <th>Lean 定理証明</th>
            <th class="col-archsig">SHIGURE エンジン（ArchSig）</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><strong>主な対象</strong></td>
            <td>ソースコード</td>
            <td>形式仕様・振る舞い</td>
            <td>数学的命題</td>
            <td class="col-archsig">ソフトウェアアーキテクチャ</td>
          </tr>
          <tr>
            <td><strong>数学的基盤</strong></td>
            <td>グラフ理論・抽象解釈</td>
            <td>数理論理・状態遷移系</td>
            <td>依存型理論</td>
            <td class="col-archsig">代数幾何・層理論・スキーム・スタック</td>
          </tr>
          <tr>
            <td><strong>基本入力</strong></td>
            <td>ソースコード</td>
            <td>形式モデル</td>
            <td>定義・命題</td>
            <td class="col-archsig">Atom 定義・Law・ArchMap（＋<code>archsig.lock</code>）</td>
          </tr>
          <tr>
            <td><strong>中心の問い</strong></td>
            <td>コードに何があるか</td>
            <td>性質は成立するか</td>
            <td>命題は証明できるか</td>
            <td class="col-archsig">どの構造・修復・合流が成立するか</td>
          </tr>
          <tr>
            <td><strong>修復探索</strong></td>
            <td>解析器に依存</td>
            <td>手法に依存</td>
            <td>個別に構成</td>
            <td class="col-archsig">標準計算（<code>archsig solve</code>）</td>
          </tr>
          <tr>
            <td><strong>複数 PR の合成</strong></td>
            <td>限定的</td>
            <td>個別にモデル化</td>
            <td>個別に構成</td>
            <td class="col-archsig">標準計算（<code>archsig compose</code>）</td>
          </tr>
          <tr>
            <td><strong>観測十分性</strong></td>
            <td>解析器に依存</td>
            <td>個別に定式化</td>
            <td>個別に定式化</td>
            <td class="col-archsig">標準計算（<code>archsig plan-obs</code>）</td>
          </tr>
          <tr>
            <td><strong>並行 AI 改修での成果</strong></td>
            <td>型不一致・依存関係・呼び出し箇所</td>
            <td>不変条件を破る実行トレース（反例）</td>
            <td>許容操作に対する保存則の証明</td>
            <td class="col-archsig">各変更の保存条件、合流可否、合流を阻む障害、具体的修復候補、最小の追加観測箇所</td>
          </tr>
        </tbody>
      </table>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">PROVENANCE &amp; BOUNDARIES // SEC. 04 — 誠実な保証境界</span>
        <h2 style="color:#f4f7fa;">Lean が理論を生産し、SHIGURE が数学コストを償却する。</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">AAT 理論と Lean 検証状況 ↗</a>
    </div>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">生産側と利用側の関係</span>
        <h3>案件ごとの定理証明を書かずに、証明済み一般理論を使う</h3>
        <p>案件ごとに Lean で証明を書くのは日常開発に合いません。<strong>AAT / SHIGURE</strong> の一般定理を Lean（<code>Formal/SHIGURE/</code>）で形式化・証明し、<strong>Rust 製 SHIGURE エンジン</strong>がそれを高速で再利用可能なアルゴリズムとして実装。適用範囲内であれば検算可能な <code>evidence</code> つきで厳密計算できます。</p>
        <div class="engine-tags">
          <span class="engine-tag">Lean: 一般定理の数学的正当性</span>
          <span class="engine-tag">Rust SHIGURE: 高速な厳密計算</span>
          <span class="engine-tag">archsig.lock: コード鮮度管理</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--yamabuki-bright);">保証の明確な区別とハブ構成</span>
        <h3>異なる保証を決して混同せず、不足時は推測しない</h3>
        <p><strong>実コード観測の忠実性</strong>（<code>archsig.lock</code>）、<strong>Lean カーネルの定理証明</strong>、<strong>Rust 実装の計算結果</strong>は明確に区別します。ArchSig は単体完結しつつ、前段で <code>static_analysis</code> と <code>llm_candidate</code> を取り込み、後段の TLA+（TLC）と双方向連携するハブとして機能。観測不足や範囲外では推測せず必ず <code>undetermined</code> を返します。</p>
        <div class="engine-tags">
          <span class="engine-tag">0 / false の推測埋め禁止</span>
          <span class="engine-tag">proof_scope 明記</span>
          <span class="engine-tag">TLA+ 双方向ハブ</span>
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ADOPTION // SEC. 05 — 数学の前提知識は不要</span>
        <h2>入口はカジュアルに：必要なのは手元の PRD 1 枚だけ。</h2>
      </div>
      <a class="btn btn-arch-primary" href="../quickstart/">15 分デモを始める →</a>
    </div>
    <p style="max-width:72ch; color:var(--sumi-soft); margin:0 0 28px;">
      ArchSig を使い始めるのに、代数幾何や形式仕様をゼロから手書きする必要はありません。既存リポジトリと PRD 1 枚（または守りたい規約メモ）を <strong>同梱 6 SKILL</strong> を入れた AI エージェントへ渡すだけで、スキーマ・Law・ArchMap の組み立てから厳密検証・修復探索まで走り出せます。
    </p>
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">NEXT // ARCHITECTURE</span>
        <h3>Unified DSL と SHIGURE エンジン →</h3>
        <p>全体構成ブループリント図、厳密型と 7 つの Law プリミティブ、Rust 計算バックエンドの内部構造。</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>同梱 SKILL 6 本と可視化ガイド →</h3>
        <p>日常チェック・PR 差分・設計探索・Layer 1＋Layer 2+ 単体 HTML 可視化の使い分け。</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>実践ユースケース集 →</h3>
        <p>複数 PR 同時マージ、競合トリアージ、TLA+ 往復の具体的な実践手順。</p>
      </a>
    </div>
  </div>
</section>
