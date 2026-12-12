---
layout: archsig.njk
lang: ja
navSection: why
docsLayout: false
title: "Why ArchSig? — 設計を勘で守る時代は終わりだ"
description: "AI がコードを書く速度は人間の読解速度を超えた。静的解析・LLM レビュー・独立した形式モデルそれぞれの限界を、ArchSig と SHIGURE エンジンがどう解決するか。"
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
      開発のボトルネックは <em>「どう書くか」</em> から <em>「守りたい性質を壊していないか確かめること」</em> へ移りました。
      <strong>ArchSig</strong> は「コードを読む作業」と「ルールを満たすかの厳密計算」を分離し、アーキテクチャの検証・修復・マージ判定を直接計算できるようにします。
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="../quickstart/">5 分クイックスタート →</a>
      <a class="btn btn-arch-ghost" href="../architecture/">DSL と SHIGURE エンジンを見る</a>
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
        <span class="arch-stat-label">同梱 6 SKILL で今日から開始</span>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">DIAGNOSIS // SEC. 01 — 既存手法の限界</span>
        <h2>なぜ AI 開発が速くなると、従来のチェック手法は追いつかないのか。</h2>
      </div>
      <span class="coord">構文解析 ≠ 意味の理解 ≠ 厳密計算</span>
    </div>
    <div class="trilemma-grid">
      <div class="trilemma-card">
        <span class="trilemma-tag">01 // 静的解析・Linter・型チェッカ</span>
        <h3>構文と型は見えても、業務ルールは分からない。</h3>
        <p>型や依存グラフは高速に解析できても、サービスをまたぐ業務不変条件や並行 PR どうしの隠れた競合までは扱えません。</p>
        <div class="trilemma-limit">限界: 局所的な構文のみ。修復探索やマージ判定は不可。</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">02 // LLM 単体のコードレビュー</span>
        <h3>意味は読めるが、検証は「確率的な推測」。</h3>
        <p>多言語コードの意図を読むのは得意でも、ルール判定まで推測に任せるとエッジケースの見落としや根拠のない「問題なし」が起きます。</p>
        <div class="trilemma-limit">限界: 再現性がなく、不能原因の厳密な特定ができない。</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">03 // 独立した形式モデル（TLA+ / Alloy 等）</span>
        <h3>初日は厳密でも、スプリントを重ねると乖離する。</h3>
        <p>案件ごとの形式仕様や定理証明は保守コストが高く、日々のコード更新とともに静かに陳腐化しがちです。</p>
        <div class="trilemma-limit">限界: 実コードとの乖離（ドリフト）が起きやすい。</div>
      </div>
    </div>
    <div class="trilemma-break">
      <div>
        <span class="coord" style="color:var(--seiji-bright);">APPROACH // 読解と計算を分ける</span>
        <h3>ArchSig の解決策：コード読解とルール計算を完全に分ける。</h3>
        <p>静的解析と AI エージェント（同梱 6 SKILL）に実コードの読解を任せ、行番号と <code>archsig.lock</code> で実ソースに固定。観測事実と Law を <strong>Rust 製 SHIGURE エンジン</strong>へ渡し、検証・修復探索・複数 PR のマージ判定を決定論的に計算します。</p>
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
      建築に構造力学があるように、ソフトウェアアーキテクチャにも設計対象を直接計算するための数学があります。
    </p>
    <div class="arch-essence-grid">
      <div class="arch-essence-card">
        <span class="coord">静的解析</span>
        <strong>解析可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">構文・型・依存グラフを機械的に解析する。</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">形式手法（TLA+ / Alloy）</span>
        <strong>検証可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">形式モデルの状態遷移を網羅的に検証する。</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">Lean 定理証明</span>
        <strong>証明可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">数学的命題を証明カーネル上で厳密に証明する。</p>
      </div>
      <div class="arch-essence-card is-archsig">
        <span class="coord" style="color:var(--seiji-bright);">SHIGURE エンジン（ArchSig）</span>
        <strong>計算可能</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#c8dae9;">修復候補・マージ可否・不能原因・次の確認箇所まで直接計算する。</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">MATRIX // SEC. 03 — 4 手法の直接比較</span>
        <h2>同じ場面（複数 AI エージェントの並行仕様変更）で比べる。</h2>
      </div>
      <span class="coord">4 手法の比較</span>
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
            <td class="col-archsig">組み込み機能（<code>archsig solve</code>）</td>
          </tr>
          <tr>
            <td><strong>複数 PR の合成</strong></td>
            <td>限定的</td>
            <td>個別にモデル化</td>
            <td>個別に構成</td>
            <td class="col-archsig">組み込み機能（<code>archsig compose</code>）</td>
          </tr>
          <tr>
            <td><strong>観測十分性</strong></td>
            <td>解析器に依存</td>
            <td>個別に定式化</td>
            <td>個別に定式化</td>
            <td class="col-archsig">組み込み機能（<code>archsig plan-obs</code>）</td>
          </tr>
          <tr>
            <td><strong>並行 AI 改修での成果</strong></td>
            <td>型不一致・呼び出し箇所</td>
            <td>不変条件を破る反例トレース</td>
            <td>許容操作の保存則証明</td>
            <td class="col-archsig">マージ可否・競合原因・具体的修復候補・最小の追加確認箇所</td>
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
        <span class="coord">GUARANTEES // SEC. 04 — 保証の範囲</span>
        <h2 style="color:#f4f7fa;">Lean が数学を一度証明し、SHIGURE が日々の開発で計算する。</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">AAT 理論と Lean 検証状況 ↗</a>
    </div>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">LEAN ＋ RUST エンジン</span>
        <h3>案件ごとの証明を書かずに、証明済み理論を使う</h3>
        <p><strong>AAT / SHIGURE</strong> の一般定理を Lean で一度証明し、<strong>Rust 製 SHIGURE エンジン</strong>に高速な計算アルゴリズムとして実装しました。日々の開発で検算可能な根拠つきの結果を得られます。</p>
        <div class="engine-tags">
          <span class="engine-tag">Lean: 一般定理の正当性</span>
          <span class="engine-tag">Rust: 高速な厳密計算</span>
          <span class="engine-tag">archsig.lock: コード鮮度管理</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--yamabuki-bright);">明確な境界と誠実な判定</span>
        <h3>保証を混同せず、データ不足のときは推測しない</h3>
        <p>コード観測の鮮度・Lean 定理証明・Rust 実行結果は明確に区別します。単体で完結しつつ TLA+（TLC）とも連携し、情報不足のときは推測で埋めず必ず <code>undetermined</code> を返します。</p>
        <div class="engine-tags">
          <span class="engine-tag">0 / false の推測埋め禁止</span>
          <span class="engine-tag">観測の来歴を分離</span>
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
        <h2>始めるのに必要なのは、手元の PRD 1 枚だけ。</h2>
      </div>
      <a class="btn btn-arch-primary" href="../quickstart/">5 分クイックスタート →</a>
    </div>
    <p style="max-width:72ch; color:var(--sumi-soft); margin:0 0 28px;">
      代数幾何や形式仕様を手書きする必要はありません。リポジトリと PRD 1 枚を <strong>同梱 6 SKILL</strong> を入れた AI エージェントへ渡すだけで、検証から修復探索まで走り出せます。
    </p>
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">NEXT // ARCHITECTURE</span>
        <h3>Unified DSL と SHIGURE エンジン →</h3>
        <p>全体構成ブループリント図、7 つの Law プリミティブ、Rust 計算バックエンド。</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>同梱 SKILL 6 本と可視化ガイド →</h3>
        <p>Claude Code・Codex・Cursor で 30 秒導入＋対話 HTML 図の生成。</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>実践ユースケース集 →</h3>
        <p>仕様監査・複数 PR 合流・TLA+ 往復の具体的な実践手順。</p>
      </a>
    </div>
  </div>
</section>
