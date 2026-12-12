---
layout: archsig.njk
lang: ja
navSection: quickstart
docsLayout: false
title: "クイックスタート（5 分）— ArchSig v0.6.0"
description: "ArchSig v0.6.0 単体バイナリを導入し、最小の請求不変条件でバグを検出し、solve で修復候補を計算して修正を確認するまでを 5 分で体験。"
order: 253
llmsLabel: "ArchSig Quick Start (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">HANDS-ON // 5 分</span>
      <span class="coord">単体 RUST バイナリ · 外部ランタイム不要</span>
      <span class="coord">導入 → バグ検出 → 修復計算 → 再検証</span>
    </div>
    <h1 class="arch-display arch-display-ja">最初のバグ検出から修復候補の計算まで、<br><span class="arch-accent">5 分で体験する。</span></h1>
    <p class="arch-manifesto-sub">
      単体 <code>archsig</code> バイナリを導入し、バグを含んだ請求計算に 1 本の Law を書いて行番号つきで違反を検出、さらに <code>solve</code> で最小の修正案を計算します。
    </p>
    <div class="install-box" style="max-width:740px;">
      <code>cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</code>
      <button class="copy-btn" type="button" data-copy-text="cargo build --manifest-path tools/archsig/Cargo.toml --release --locked">Copy</button>
    </div>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バイナリをダウンロード ↗</a>
      <a class="btn btn-arch-ghost" href="../skills/">同梱 AI SKILL から始める →</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">WALKTHROUGH // SEC. 01 — 4 ステップ体験</span>
        <h2>導入し、Law を 1 本書き、バグを捕まえて修復案を計算する。</h2>
      </div>
      <span class="coord">/TMP/DEMO-ARCHSIG で完結</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 01</span>
          <h3>ArchSig をインストールする</h3>
        </div>
        <p><a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">GitHub Releases から {{ site.archsigVersion }} バイナリ</a>をダウンロードし、<code>bin/archsig</code> に <code>PATH</code> を通します（上の Cargo コマンドでビルドしても構いません）。動作を確認します。</p>
<pre class="qs-code">archsig version</pre>
        <p style="margin-top:10px; font-size:0.88rem; color:var(--sumi-soft);">リリースバンドルの検証手順や診断コマンドは <a href="../docs/troubleshooting/">トラブルシューティング</a> を参照してください。</p>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 02</span>
          <h3>バグ 1 件と Law 1 本を書く（2 分）</h3>
        </div>
        <p>意図的な計算バグ（<code>1000 - 300 != 800</code>）を含む小さな TypeScript ファイルを用意し、ワークスペース初期化・スキーマと Law の定義・観測記録を行います。</p>
<pre class="qs-code">mkdir -p /tmp/demo-archsig/src &amp;&amp; cd /tmp/demo-archsig

cat &lt;&lt;'EOF' &gt; src/billing.ts
export function calcInvoice() {
  const subtotal = 1000, discount = 300;
  return { subtotal, discount, total: 800 }; // bug: 1000 - 300 != 800
}
EOF

archsig init --name BillingDemo --root .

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
EOF

archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.ts:1-4 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800</pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 03</span>
          <h3>違反を検出し、修復案を計算して修正を検証する</h3>
        </div>
        <p><code>verify</code> で行番号つき違反を検出し、<code>solve --optimize</code> で最小の修正案（<code>dd = -100</code>、つまり <code>discount = 200</code>）を計算します。コードを直して再検証すれば完了です。</p>
<pre class="qs-code"><span class="tok-muted"># 1. 違反を検出 -&gt; exit 1（src/billing.ts:1-4 で refuted）</span>
archsig verify --snapshot v1 -H

<span class="tok-muted"># 2. 最小修復案を計算 -&gt; exit 0（dd = -100 -&gt; discount = 200 を提案）</span>
archsig solve --change BillingRules.adjust_discount --snapshot v1 --optimize -H

<span class="tok-muted"># 3. src/billing.ts を修正（discount = 200）し、v2 を記録して再検証</span>
cat &lt;&lt;'EOF' &gt; src/billing.ts
export function calcInvoice() {
  const subtotal = 1000, discount = 200;
  return { subtotal, discount, total: 800 };
}
EOF

archsig record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.ts:1-4 \
  --subject inv1:Invoice --set discount=200

archsig verify --snapshot v2 -H   <span class="tok-type"># exit 0（established）</span>
archsig diff v1 v2 -H             <span class="tok-type"># invariant_fixed を確認</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 04</span>
          <h3>次へ：同梱 AI SKILL で実リポジトリに適用する</h3>
        </div>
        <p>実プロジェクトで <code>.atoms</code> や <code>.law</code>、<code>archsig record</code> を手で書く必要はありません。同梱の <code>skills/</code> を Claude Code・Codex・Cursor・Antigravity へ配置し、PRD や設計規約を渡すだけでエージェントが自動でワークスペースを組み立てます。</p>
        <div class="pane-actions" style="margin-top:14px;">
          <a class="btn btn-arch-primary" href="../skills/">同梱 AI SKILL 6 本をセットアップ →</a>
          <a class="btn btn-arch-ghost" href="../docs/use-cases/" style="color:var(--sumi); border-color:var(--border-strong);">実践ユースケースを見る</a>
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">CLI OUTPUT // SEC. 02 — 分かりやすい終了コード</span>
        <h2 style="color:#f4f7fa;">人間向け要約は <code>-H</code>。既定は決定論的 JSON。</h2>
      </div>
      <span class="coord">CI・スクリプト連携対応</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:16px;">
      ターミナルでは <code>-H</code>（<code>--human</code>）を付けると行番号つき要約が表示されます。省略すると CI や AI エージェント向けの正規 1 行 JSON が出力されます。
    </p>
    <div class="verdict-strip">
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>established · exit 0</span>
        <p>必須 Law の成立、または検算可能な根拠つきの修復候補が確定しました。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>refuted · exit 1</span>
        <p>具体的な Law 違反・競合・不成立条件が、ソースコードの行番号つきで特定されました。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>undetermined · exit 2</span>
        <p>観測不足または適用範囲外です。推測で埋めず、次に確認すべき箇所を提示します。</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI AGENT WORKFLOW</span>
        <h3>同梱 AI SKILL 6 本 →</h3>
        <p>Claude Code・Codex・Cursor に配置し、プロンプト 1 本で検証や可視化を実行する。</p>
      </a>
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">DEEP DIVE</span>
        <h3>Unified DSL と SHIGURE エンジン →</h3>
        <p>7 つの Law プリミティブ、厳密型、Rust 代数バックエンドの仕組みを見る。</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16 コマンドリファレンス →</h3>
        <p>全コマンド・フラグ・JSON 出力仕様・終了コードの詳細。</p>
      </a>
    </div>
  </div>
</section>
