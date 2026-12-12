---
layout: archsig.njk
lang: ja
navSection: quickstart
docsLayout: false
title: "クイックスタート（最初の15分）— ArchSig v0.6.0"
description: "ArchSig v0.6.0 単体 Rust バイナリの確認と 31 ケーススモークテストから、billing 不変条件の init・record・verify・solve・explain・diff までを 15 分で完走。"
order: 253
llmsLabel: "ArchSig Quick Start (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">HANDS-ON // 最初の 15 分</span>
      <span class="coord">外部ランタイム不要 · 単体 RUST バイナリ</span>
      <span class="coord">31 ケーススモークテスト ＋ 修復一周デモ</span>
    </div>
    <h1 class="arch-display arch-display-ja">導入から検証・修復計算まで、<br><span class="arch-accent">15 分で一周する。</span></h1>
    <p class="arch-manifesto-sub">
      単体 <code>archsig</code> バイナリの確認と 31 ケースの同梱スモークテストに続き、請求不変条件を題材に
      <code>init</code> → <code>record</code> → <code>verify</code> → <code>solve</code> → <code>verify --on</code> → <code>diff</code> の完全サイクルを実行します。
    </p>
    <div class="install-box" style="max-width:740px;">
      <code>cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</code>
      <button class="copy-btn" type="button" data-copy-text="cargo build --manifest-path tools/archsig/Cargo.toml --release --locked">Copy</button>
    </div>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バイナリをダウンロード ↗</a>
      <a class="btn btn-arch-ghost" href="../skills/">同梱 6 SKILL から始める →</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">WALKTHROUGH // SEC. 01 — ステップ実行手順</span>
        <h2>バイナリ検証、最小 Unified DSL 記述、そして修復候補の計算。</h2>
      </div>
      <span class="coord">/TMP/DEMO-ARCHSIG で完結</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 01</span>
          <h3>リリースバンドルの確認と 31 ケーススモークテスト</h3>
        </div>
        <p><a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} リリースアーカイブ</a>を展開（または Rust 2024 edition でビルド）し、<code>archsig version</code> と純粋 POSIX <code>sh</code> のスモークテスト（Python / <code>jq</code> 不要）を実行します。</p>
<pre class="qs-code">bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version

<span class="tok-muted"># 全 31 ケース（UC-1〜UC-10・負例契約・SKILL リンク）を一括検証</span>
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
<span class="tok-type"># =&gt; ALL CHECKS PASSED (31 cases)</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 02</span>
          <h3>一時ワークスペース初期化と最小 Unified DSL の作成</h3>
        </div>
        <p>サンプルのソースファイルとワークスペースを作成し、<code>schemas/billing.atoms</code>・<code>laws/billing.law</code>・<code>maps/billing.archmap</code> を登録します。</p>
<pre class="qs-code">mkdir -p /tmp/demo-archsig/src &amp;&amp; cd /tmp/demo-archsig
cat &lt;&lt;'EOF' &gt; src/billing.rs
pub fn calc() -&gt; i64 { 800 }
EOF

"$cli" init --name BillingDemo --root .

cat &lt;&lt;'EOF' &gt; schemas/billing.atoms
schema Billing version 1 {
  entity Invoice "invoice" {
    subtotal: Q "gross amount";
    discount: Q "discount";
    total: Q "net total";
  }
}
EOF

cat &lt;&lt;'EOF' &gt; laws/billing.law
law BillingRules using Billing {
  invariant required balanced(i: Invoice) {
    i.subtotal - i.discount == i.total and i.total &gt;= 0
  }
  change adjust_discount(i: Invoice, dd: Q) {
    fix i.subtotal; fix i.total;
    allow i.discount = i.discount + dd;
  }
}
EOF

cat &lt;&lt;'EOF' &gt; maps/billing.archmap
archmap BillingObs using Billing {}
EOF

cat &lt;&lt;'EOF' &gt; archsig.workspace
workspace BillingDemo {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
}
EOF</pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 03</span>
          <h3>観測記録・検証（反証）・修復探索・候補ハンドル上での事前検証</h3>
        </div>
        <p>書式検査のうえ初期観測を記録（<code>archsig.lock</code> が自動生成）し、違反検出から修復候補ハンドルの生成・事前再検証までを一気に走らせます。</p>
<pre class="qs-code"><span class="tok-muted"># 1. 書式検査と初期観測 v1 の記録（archsig.lock を自動更新）</span>
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

<span class="tok-muted"># 2. 検証 -&gt; exit 1（refuted: 1000 - 300 != 800）</span>
"$cli" verify --snapshot v1 -H

<span class="tok-muted"># 3. 修復探索 -&gt; exit 0（established、型付きハンドル h_sol_... を発行）</span>
"$cli" solve --change BillingRules.adjust_discount --snapshot v1

<span class="tok-muted"># 4. 根拠の確認と候補ハンドル上での再検証（h_sol_XXXXXX は実出力に置換）</span>
"$cli" explain h_sol_XXXXXX -H
"$cli" verify --on h_sol_XXXXXX#0 -H   <span class="tok-type"># exit 0（修復候補上で成立）</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 04</span>
          <h3>差分スナップショット <code>v2</code> を記録し <code>diff</code> で解消を確認</h3>
        </div>
        <p>実コードを修正（<code>discount = 200</code>）した後、<code>v1</code> を継承した <code>v2</code> を記録して再検証・差分比較します。</p>
<pre class="qs-code">"$cli" record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set discount=200

"$cli" verify --snapshot v2 -H         <span class="tok-type"># exit 0（established）</span>
"$cli" diff v1 v2 -H                   <span class="tok-type"># invariant_fixed を確認</span></pre>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">CLI CONTRACT // SEC. 02 — 決定論的出力と終了コード</span>
        <h2 style="color:#f4f7fa;">既定は 1 行の正規 JSON。人間向け要約は <code>-H</code> で即表示。</h2>
      </div>
      <span class="coord">FORMAT: ARCHSIG.RESPONSE/1</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:16px;">
      スクリプト・AI エージェント連携には <code>--format json</code>（既定）、目視確認には <code>--format pretty</code> または 1 始まり行番号つきの <code>-H</code> / <code>--human</code> を使います。
    </p>
    <div class="verdict-strip">
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>established · exit 0</span>
        <p>Law の成立または実行可能な修復候補が、検算可能な <code>evidence</code> と型付きハンドルつきで確定。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>refuted · exit 1</span>
        <p>1 始まりソース行範囲つきで、具体的な Law 違反・競合・不成立条件を確定。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>undetermined · exit 2</span>
        <p>観測不足または適用範囲外。入力・実行系エラーは <code>64/65/69/70</code>、中断は <code>124/130/143</code> を返します。</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI AGENT WORKFLOW</span>
        <h3>同梱 SKILL 6 本と可視化 →</h3>
        <p>Codex や Claude Code へ配置し、PRD 1 枚からワークフローを自動駆動する。</p>
      </a>
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">DEEP DIVE</span>
        <h3>Unified DSL と SHIGURE エンジン →</h3>
        <p>7 つの Law プリミティブ、厳密型システム、Rust 代数バックエンドの全体像。</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16 コマンドリファレンス →</h3>
        <p>全フラグ、JSON スキーマ、<code>UndeterminedCode</code> 回復手順の詳細。</p>
      </a>
    </div>
  </div>
</section>
