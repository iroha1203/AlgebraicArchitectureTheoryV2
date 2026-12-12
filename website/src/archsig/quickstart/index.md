---
layout: archsig.njk
lang: en
navSection: quickstart
docsLayout: false
title: "Quick Start (First 15 Minutes) — ArchSig v0.6.0"
description: "Verify the standalone ArchSig v0.6.0 Rust binary, run the 31-case smoke test, and complete the full billing invariant cycle from init to verify, solve, explain, and diff."
order: 203
llmsLabel: "ArchSig Quick Start (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">HANDS-ON // FIRST 15 MINUTES</span>
      <span class="coord">ZERO RUNTIME · SINGLE RUST BINARY</span>
      <span class="coord">31-CASE SMOKE TEST + FULL REPAIR CYCLE</span>
    </div>
    <h1 class="arch-display">Zero to verified repair<br><span class="arch-accent">in 15 minutes.</span></h1>
    <p class="arch-manifesto-sub">
      Verify the standalone <code>archsig</code> binary, run the bundled 31-case POSIX smoke test, and execute a complete
      <code>init</code> → <code>record</code> → <code>verify</code> → <code>solve</code> → <code>verify --on</code> → <code>diff</code> cycle on a billing invariant.
    </p>
    <div class="install-box" style="max-width:740px;">
      <code>cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</code>
      <button class="copy-btn" type="button" data-copy-text="cargo build --manifest-path tools/archsig/Cargo.toml --release --locked">Copy</button>
    </div>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download Prebuilt {{ site.archsigVersion }} ↗</a>
      <a class="btn btn-arch-ghost" href="../skills/">Or Start with 6 AI SKILLs →</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">WALKTHROUGH // SEC. 01 — STEP-BY-STEP EXECUTION</span>
        <h2>Verify the binary, author a minimal Unified DSL, and compute a repair.</h2>
      </div>
      <span class="coord">ISOLATED DEMO IN /TMP/DEMO-ARCHSIG</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 01</span>
          <h3>Verify the Release Bundle &amp; Run the 31-Case Smoke Test</h3>
        </div>
        <p>Extract the <a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} release archive</a> (or build from source with Rust 2024 edition). Check <code>archsig version</code> and run the pure POSIX <code>sh</code> smoke test (no Python or <code>jq</code> required):</p>
<pre class="qs-code">bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version

<span class="tok-muted"># Run all 31 UC-1..UC-10, negative contract, and SKILL link checks</span>
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
<span class="tok-type"># =&gt; ALL CHECKS PASSED (31 cases)</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 02</span>
          <h3>Initialize an Isolated Workspace &amp; Write Minimal Unified DSL</h3>
        </div>
        <p>Create a sample source file, initialize the workspace skeleton, and author <code>schemas/billing.atoms</code>, <code>laws/billing.law</code>, and <code>maps/billing.archmap</code>:</p>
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
          <h3>Record, Verify (Refuted), Solve, and Verify the Candidate Handle</h3>
        </div>
        <p>Check formatting, record an observed snapshot (which automatically populates <code>archsig.lock</code>), detect the violation, compute the exact repair candidate handle, and verify it <em>before</em> editing code:</p>
<pre class="qs-code"><span class="tok-muted"># 1. Check formatting and record v1 (auto-generates archsig.lock)</span>
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

<span class="tok-muted"># 2. Verify v1 -&gt; exit 1 (refuted: 1000 - 300 != 800)</span>
"$cli" verify --snapshot v1 -H

<span class="tok-muted"># 3. Solve minimal repair -&gt; exit 0 (established, emits handle h_sol_...)</span>
"$cli" solve --change BillingRules.adjust_discount --snapshot v1

<span class="tok-muted"># 4. Inspect evidence and verify the candidate handle (replace h_sol_XXXXXX)</span>
"$cli" explain h_sol_XXXXXX -H
"$cli" verify --on h_sol_XXXXXX#0 -H   <span class="tok-type"># exit 0 (established on repaired candidate)</span></pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">STEP 04</span>
          <h3>Record Incremental Snapshot <code>v2</code> and Confirm with <code>diff</code></h3>
        </div>
        <p>After updating production code (<code>discount = 200</code>), record an incremental snapshot extending <code>v1</code>, re-verify, and confirm <code>invariant_fixed</code>:</p>
<pre class="qs-code">"$cli" record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set discount=200

"$cli" verify --snapshot v2 -H         <span class="tok-type"># exit 0 (established)</span>
"$cli" diff v1 v2 -H                   <span class="tok-type"># confirms invariant_fixed</span></pre>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">CLI CONTRACT // SEC. 02 — DETERMINISTIC OUTPUT &amp; EXIT CODES</span>
        <h2 style="color:#f4f7fa;">Canonical single-line JSON by default; <code>-H</code> for humans.</h2>
      </div>
      <span class="coord">FORMAT: ARCHSIG.RESPONSE/1</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:16px;">
      Use <code>--format json</code> (default) for scripts and AI agents, <code>--format pretty</code> for indented JSON, or <code>-H</code> / <code>--human</code> for concise terminal summaries with 1-based source locations.
    </p>
    <div class="verdict-strip">
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>established · exit 0</span>
        <p>Law holds or feasible repair candidates were found with inspectable <code>evidence</code> and typed handles.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>refuted · exit 1</span>
        <p>Concrete Law violation, conflict, or unsatisfiable condition found with 1-based source line anchors.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>undetermined · exit 2</span>
        <p>Missing observations or applicability bound reached. Input/runtime errors use <code>64/65/69/70</code>; interrupts use <code>124/130/143</code>.</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI AGENT WORKFLOW</span>
        <h3>6 Bundled SKILLs &amp; Visualization →</h3>
        <p>Install the SKILLs into Codex or Claude Code so your agent drives the workflow from a single PRD.</p>
      </a>
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">DEEP DIVE</span>
        <h3>Unified DSL &amp; SHIGURE Engine →</h3>
        <p>Explore the 7 Law primitives, exact type system, and Rust algebraic solver backends.</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16-Command Reference →</h3>
        <p>Complete flags, JSON schema, and <code>UndeterminedCode</code> recovery table.</p>
      </a>
    </div>
  </div>
</section>
