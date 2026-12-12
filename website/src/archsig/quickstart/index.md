---
layout: archsig.njk
lang: en
navSection: quickstart
docsLayout: false
title: "Quick Start (5 Minutes) — ArchSig v0.6.0"
description: "Install the standalone ArchSig v0.6.0 binary, write one billing Law, catch a bug with exact line numbers, compute the repair with solve, and verify the fix in 5 minutes."
order: 203
llmsLabel: "ArchSig Quick Start (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">HANDS-ON // 5 MINUTES</span>
      <span class="coord">SINGLE RUST BINARY · ZERO RUNTIME</span>
      <span class="coord">INSTALL → CATCH BUG → COMPUTE FIX → VERIFY</span>
    </div>
    <h1 class="arch-display">Catch your first bug and compute the fix<br><span class="arch-accent">in 5 minutes.</span></h1>
    <p class="arch-manifesto-sub">
      Install the standalone <code>archsig</code> binary, model a broken billing calculation in a few lines, catch the invariant violation with exact line numbers, and let ArchSig compute the repair.
    </p>
    <div class="install-box" style="max-width:740px;">
      <code>cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</code>
      <button class="copy-btn" type="button" data-copy-text="cargo build --manifest-path tools/archsig/Cargo.toml --release --locked">Copy</button>
    </div>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download Prebuilt {{ site.archsigVersion }} ↗</a>
      <a class="btn btn-arch-ghost" href="../skills/">Or Use with AI SKILLs →</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">WALKTHROUGH // SEC. 01 — 4-STEP QUICK START</span>
        <h2>Install, write one Law, catch a bug, and compute the repair.</h2>
      </div>
      <span class="coord">ISOLATED DEMO IN /TMP/DEMO-ARCHSIG</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 01</span>
          <h3>Install ArchSig</h3>
        </div>
        <p>Download the prebuilt <a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} binary from GitHub Releases</a> and place <code>bin/archsig</code> on your <code>PATH</code> (or build from source with Cargo above). Confirm it runs:</p>
<pre class="qs-code">archsig version</pre>
        <p style="margin-top:10px; font-size:0.88rem; color:var(--sumi-soft);">Need release checksum verification or diagnostics? See <a href="../docs/troubleshooting/">Troubleshooting</a>.</p>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 02</span>
          <h3>Write 1 Bug + 1 Law (2 min)</h3>
        </div>
        <p>Create a tiny TypeScript file with an intentional billing bug (<code>1000 - 300 != 800</code>), initialize a workspace, declare the schema and Law, and record what is in the code:</p>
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
          <h3>Catch the Violation, Compute the Repair &amp; Verify the Fix</h3>
        </div>
        <p>Run <code>verify</code> to catch the violation with exact line numbers, run <code>solve --optimize</code> to compute the minimal repair (<code>dd = -100</code>, i.e. <code>discount = 200</code>), then update the code and confirm it passes:</p>
<pre class="qs-code"><span class="tok-muted"># 1. Catch the violation -&gt; exit 1 (refuted at src/billing.ts:1-4)</span>
archsig verify --snapshot v1 -H

<span class="tok-muted"># 2. Compute the minimal repair -&gt; exit 0 (proposes dd = -100 -&gt; discount = 200)</span>
archsig solve --change BillingRules.adjust_discount --snapshot v1 --optimize -H

<span class="tok-muted"># 3. Fix src/billing.ts (discount = 200), record v2, and re-verify</span>
cat &lt;&lt;'EOF' &gt; src/billing.ts
export function calcInvoice() {
  const subtotal = 1000, discount = 200;
  return { subtotal, discount, total: 800 };
}
EOF

archsig record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.ts:1-4 \
  --subject inv1:Invoice --set discount=200

archsig verify --snapshot v2 -H   <span class="tok-type"># exit 0 (established)</span>
archsig diff v1 v2 -H             <span class="tok-type"># confirms invariant_fixed</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 04</span>
          <h3>Next: Run It on Your Real Repo with AI SKILLs</h3>
        </div>
        <p>On a real codebase, you never have to write <code>.atoms</code>, <code>.law</code>, or <code>archsig record</code> commands by hand. Copy the bundled <code>skills/</code> folder into Claude Code, Codex, Cursor, or Antigravity, hand your agent a PRD or coding rule, and let it drive ArchSig for you.</p>
        <div class="pane-actions" style="margin-top:14px;">
          <a class="btn btn-arch-primary" href="../skills/">Set Up the 6 AI SKILLs →</a>
          <a class="btn btn-arch-ghost" href="../docs/use-cases/" style="color:var(--sumi); border-color:var(--border-strong);">Browse Practical Use Cases</a>
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">CLI OUTPUT // SEC. 02 — PREDICTABLE EXIT CODES</span>
        <h2 style="color:#f4f7fa;">Human-readable with <code>-H</code>. Canonical JSON by default.</h2>
      </div>
      <span class="coord">SCRIPT &amp; CI FRIENDLY</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:16px;">
      Add <code>-H</code> (<code>--human</code>) in the terminal for concise summaries with line numbers, or omit it for deterministic single-line JSON in CI and AI agents.
    </p>
    <div class="verdict-strip">
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>established · exit 0</span>
        <p>All required Laws hold, or valid repair candidates were computed with inspectable evidence.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>refuted · exit 1</span>
        <p>Concrete Law violation, conflict, or unsatisfiable condition found with exact source line numbers.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>undetermined · exit 2</span>
        <p>Missing observations or applicability bound reached—ArchSig refuses to guess and tells you what to inspect next.</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI AGENT WORKFLOW</span>
        <h3>6 Bundled AI SKILLs →</h3>
        <p>Connect ArchSig to Claude Code, Codex, or Cursor and run checks from a single prompt.</p>
      </a>
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">DEEP DIVE</span>
        <h3>Unified DSL &amp; SHIGURE Engine →</h3>
        <p>Explore the 7 Law primitives, exact types, and Rust algebraic solver backends.</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16-Command Reference →</h3>
        <p>All commands, flags, JSON output format, and exit codes.</p>
      </a>
    </div>
  </div>
</section>
