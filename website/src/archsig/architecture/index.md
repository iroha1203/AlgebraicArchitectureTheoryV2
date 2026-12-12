---
layout: archsig.njk
lang: en
navSection: architecture
docsLayout: false
title: "Architecture — Unified DSL & SHIGURE Engine | ArchSig v0.6.0"
description: "Inside ArchSig v0.6.0: architectural blueprint diagram, the Unified DSL 7-primitive showcase (.atoms / .law / .archmap), exact types, Rust SHIGURE engine backends, and archsig.lock SSOT."
order: 202
llmsLabel: "ArchSig Architecture: DSL & Engine (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">ARCHITECTURE // BLUEPRINT</span>
      <span class="coord">UNIFIED DSL + RUST SHIGURE ENGINE</span>
      <span class="coord">ZERO EXTERNAL RUNTIME · LANGUAGE-AGNOSTIC</span>
    </div>
    <h1 class="arch-display">One Unified DSL.<br><span class="arch-accent">One Rust Algebraic Engine.</span></h1>
    <p class="arch-manifesto-sub">
      ArchSig v0.6.0 enforces a clean boundary between <strong>language-specific code observation</strong> and <strong>exact algebraic computation</strong>.
      Every polyglot repository compiles into one canonical UTF-8 DSL and one Unified Architecture IR—verified, repaired, merged, and audited inside a single standalone Rust binary.
    </p>
    <div class="blueprint-frame" role="img" aria-label="ArchSig v0.6.0 five-stage architecture: Source Code SSOT and archsig.lock, Observation Layer with Static Analysis and 6 LLM SKILLs, Unified DSL (.atoms, .law, .archmap), Rust SHIGURE Engine, and Auditable Output with TLA+ Round-Trip">
      <svg viewBox="0 0 1120 310" fill="none" xmlns="http://www.w3.org/2000/svg">
        <defs>
          <marker id="arr-seiji" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#4fd1c5"/>
          </marker>
          <marker id="arr-amber" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#ecc94b"/>
          </marker>
        </defs>
        <!-- Subtle blueprint grid ticks -->
        <rect x="6" y="6" width="1108" height="298" stroke="#25303c" stroke-width="1" stroke-dasharray="4 4"/>
        <!-- Stage 1: Source Code SSOT -->
        <rect x="24" y="54" width="184" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="24" y="54" width="184" height="26" fill="#151f29"/>
        <text x="36" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">01 // SSOT</text>
        <text x="36" y="106" fill="#f4f7fa" font-family="Inter, sans-serif" font-size="14" font-weight="600">Source Code</text>
        <text x="36" y="126" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10.5">TS · Rust · Go · Py · SQL</text>
        <line x1="36" y1="142" x2="196" y2="142" stroke="#25303c"/>
        <text x="36" y="162" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="11">archsig.lock</text>
        <text x="36" y="180" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">SHA-256 · byte spans</text>
        <text x="36" y="196" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">@ "path:L1-L2" fresh</text>
        <!-- Arrow 1 -> 2 -->
        <line x1="208" y1="135" x2="240" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji)"/>
        <!-- Stage 2: Observation Layer -->
        <rect x="244" y="54" width="194" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="244" y="54" width="194" height="26" fill="#151f29"/>
        <text x="256" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">02 // OBSERVATION</text>
        <text x="256" y="106" fill="#f4f7fa" font-family="Inter, sans-serif" font-size="14" font-weight="600">Observation Layer</text>
        <text x="256" y="130" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="10.5">· Static Analysis / LSP</text>
        <text x="256" y="148" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">· 6 Bundled LLM SKILLs</text>
        <text x="256" y="166" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="10.5">· Human-Adopted Specs</text>
        <line x1="256" y1="180" x2="426" y2="180" stroke="#25303c"/>
        <text x="256" y="198" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">Provenance-tagged facts</text>
        <!-- Arrow 2 -> 3 -->
        <line x1="438" y1="135" x2="470" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji)"/>
        <!-- Stage 3: Unified DSL -->
        <rect x="474" y="54" width="184" height="162" fill="#0e141b" stroke="#4fd1c5" stroke-width="1.4"/>
        <rect x="474" y="54" width="184" height="26" fill="#13292c"/>
        <text x="486" y="71" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">03 // UNIFIED DSL</text>
        <text x="486" y="106" fill="#f4f7fa" font-family="Inter, sans-serif" font-size="14" font-weight="600">Canonical UTF-8</text>
        <text x="486" y="130" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="11">*.atoms   (Schema)</text>
        <text x="486" y="149" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="11">*.law     (7 Prim.)</text>
        <text x="486" y="168" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="11">*.archmap (Facts)</text>
        <line x1="486" y1="182" x2="646" y2="182" stroke="#25303c"/>
        <text x="486" y="199" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">Strict types · No verdicts</text>
        <!-- Arrow 3 -> 4 -->
        <line x1="658" y1="135" x2="690" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji)"/>
        <!-- Stage 4: Rust SHIGURE Engine -->
        <rect x="694" y="42" width="194" height="186" fill="#101b22" stroke="#4fd1c5" stroke-width="2"/>
        <rect x="694" y="42" width="194" height="28" fill="#18383a"/>
        <text x="706" y="60" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600" letter-spacing="0.08em">04 // RUST CORE</text>
        <text x="706" y="96" fill="#ffffff" font-family="Inter, sans-serif" font-size="15" font-weight="700">SHIGURE Engine</text>
        <text x="706" y="116" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10.5">Unified Architecture IR</text>
        <line x1="706" y1="128" x2="876" y2="128" stroke="#284047"/>
        <text x="706" y="147" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Kleene 3-Val &amp; MUS</text>
        <text x="706" y="164" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Q/Fp RREF · SNF/CRT</text>
        <text x="706" y="181" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Gröbner · Syzygy · Artin</text>
        <text x="706" y="198" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Treewidth DP · Hankel</text>
        <text x="706" y="216" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="9.5">Grounded in Formal/SHIGURE/</text>
        <!-- Arrow 4 -> 5 -->
        <line x1="888" y1="135" x2="920" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji)"/>
        <!-- Stage 5: Auditable Output & TLA+ -->
        <rect x="924" y="54" width="172" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="924" y="54" width="172" height="26" fill="#151f29"/>
        <text x="936" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">05 // OUTPUT</text>
        <text x="936" y="106" fill="#f4f7fa" font-family="Inter, sans-serif" font-size="14" font-weight="600">Auditable Output</text>
        <text x="936" y="129" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="10.5">archsig.response/1</text>
        <text x="936" y="147" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10.5">Handles (h_sol_...)</text>
        <text x="936" y="165" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10.5">evidence.json + L1-L2</text>
        <line x1="936" y1="179" x2="1084" y2="179" stroke="#25303c"/>
        <text x="936" y="198" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">⇄ TLA+ / TLC Bridge</text>
        <!-- Feedback loop: next_actions / plan-obs & TLA+ ingest back to Observation -->
        <path d="M 1010 216 L 1010 264 L 341 264 L 341 220" stroke="#ecc94b" stroke-width="1.3" stroke-dasharray="5 4" marker-end="url(#arr-amber)"/>
        <rect x="520" y="250" width="320" height="26" fill="#080c10" stroke="#3b3520"/>
        <text x="680" y="267" text-anchor="middle" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">plan-obs · next_actions · tla ingest (feedback loop)</text>
      </svg>
      <div class="blueprint-caption">
        <span>FIG. 01 — THREE-LAYER SEPARATION &amp; FEEDBACK LOOP</span>
        <span>NO VERDICT INJECTION · PROVENANCE PRESERVED · DETERMINISTIC CANONICAL JSON</span>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">UNIFIED DSL // SEC. 01 — EXACT TYPE SYSTEM &amp; 7 ORTHOGONAL PRIMITIVES</span>
        <h2>Express any architectural property in one canonical grammar.</h2>
      </div>
      <span class="coord">NO FLOATING-POINT · FORMATTED BY ARCHSIG FMT</span>
    </div>
    <p style="max-width:74ch; color:var(--sumi-soft); margin:0 0 12px;">
      General-purpose config formats (JSON, YAML, TOML) are intentionally excluded from workspace inputs. Every schema (<code>*.atoms</code>), rule (<code>*.law</code>), and observation snapshot (<code>*.archmap</code>) shares one exact type system—rejecting implicit number-type mixing and banning pre-judged verdict flags.
    </p>
    <div class="type-ribbon" aria-label="Unified DSL exact types">
      <span class="type-pill"><strong>Z</strong> exact integers</span>
      <span class="type-pill"><strong>Q</strong> exact rationals (3/2)</span>
      <span class="type-pill"><strong>Fp(p)</strong> prime finite fields</span>
      <span class="type-pill"><strong>data</strong> algebraic ADTs</span>
      <span class="type-pill"><strong>Set&lt;T&gt; · Map&lt;K,V&gt; · List&lt;T&gt;</strong></span>
      <span class="type-pill"><strong>Ref&lt;E&gt; · Owned&lt;E, owner&gt;</strong></span>
      <span class="type-pill"><strong>arrow</strong> directed relations</span>
      <span class="type-pill"><strong>forall / exists</strong> quantifiers</span>
    </div>

    <div class="primitive-grid">
      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">01 // view</span>
          <span class="coord">PURE DERIVED QUANTITIES</span>
        </div>
        <p class="primitive-desc">Define reusable pure helper functions, pattern matches, and derived metrics over Atoms across every Law.</p>
<pre class="primitive-code"><span class="tok-kw">view</span> layer_rank(l: <span class="tok-type">Layer</span>): <span class="tok-type">Z</span> = <span class="tok-kw">match</span> l {
  Layer.Api =&gt; 0; Layer.App =&gt; 1;
  Layer.Domain =&gt; 2; Layer.Infra =&gt; 3;
};</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">02 // expose</span>
          <span class="coord">PUBLIC API BOUNDARIES</span>
        </div>
        <p class="primitive-desc">Declare observable public interfaces and observation costs—used by <code>verify</code>, <code>plan-obs</code>, and <code>compose --assemble</code>.</p>
<pre class="primitive-code"><span class="tok-kw">expose</span> public_api(b: <span class="tok-type">BillingService</span>) {
  read b.total_due <span class="tok-kw">cost</span> 1;
  read b.currency  <span class="tok-kw">cost</span> 1;
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">03 // invariant</span>
          <span class="coord">REQUIRED &amp; ADVISORY RULES</span>
        </div>
        <p class="primitive-desc">Codify business conservation laws, dependency boundaries, or schema rules with quantifiers and exact arithmetic.</p>
<pre class="primitive-code"><span class="tok-kw">invariant required</span> no_domain_to_infra(s: <span class="tok-type">System</span>) {
  <span class="tok-kw">forall</span> d <span class="tok-kw">in</span> owned&lt;Dependency&gt;(s).
    layer_rank(d.from.layer) &lt;= layer_rank(d.to.layer)
    <span class="tok-kw">and not</span> (d.from.layer == Layer.Domain <span class="tok-kw">and</span> d.to.layer == Layer.Infra)
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">04 // operation</span>
          <span class="coord">GUARDED STATE TRANSITIONS</span>
        </div>
        <p class="primitive-desc">Model guarded behavioral transitions (<code>when</code>) checked directly or exported automatically to TLA+ / TLC via <code>archsig tla export</code>.</p>
<pre class="primitive-code"><span class="tok-kw">operation</span> ship_order(o: <span class="tok-type">Order</span>)
  <span class="tok-kw">when</span> o.status == Status.Paid <span class="tok-kw">and</span> o.stock &gt;= o.qty {
  o.status' = Status.Shipped;
  o.stock'  = o.stock - o.qty;
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">05 // change</span>
          <span class="coord">PERMITTED EDITS &amp; COSTS</span>
        </div>
        <p class="primitive-desc">Pin what stays <code>fix</code>ed and declare what may vary (<code>allow ... cost C</code>) so <code>solve</code> and <code>compose --merge</code> compute valid repairs.</p>
<pre class="primitive-code"><span class="tok-kw">change</span> reroute(s: <span class="tok-type">System</span>, d: Owned&lt;Dependency, s&gt;, target: Owned&lt;Module, s&gt;) {
  <span class="tok-kw">fix</span> d.from;
  <span class="tok-kw">allow</span> d.to = target <span class="tok-kw">cost</span> 1;
  <span class="tok-kw">goal</span> <span class="tok-kw">not</span> (d.from.layer == Layer.Domain <span class="tok-kw">and</span> d.to'.layer == Layer.Infra);
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">06 // correspondence</span>
          <span class="coord">CROSS-SERVICE MORPHISMS</span>
        </div>
        <p class="primitive-desc">Link equivalent structures across services or refactored internals to verify behavior-preserving replacement via <code>compose --assemble</code>.</p>
<pre class="primitive-code"><span class="tok-kw">correspondence</span> legacy_to_v2(old: <span class="tok-type">LegacyStore</span>, new: <span class="tok-type">BucketStore</span>) {
  <span class="tok-kw">preserve</span> old.total_progress == sum_buckets(new.buckets);
}</pre>
      </div>

      <div class="primitive-card is-wide">
        <div class="primitive-head">
          <span class="primitive-kw">07 // migration</span>
          <span class="coord">MULTI-PHASE STAGED ROLLOUTS</span>
        </div>
        <p class="primitive-desc">Verify multi-step schema or service migrations (<code>phase</code>, <code>step</code>, <code>bridge</code>, <code>max_steps</code>) so every intermediate deployment state preserves required Laws via <code>compose --migrate</code>.</p>
<pre class="primitive-code"><span class="tok-kw">migration</span> storage_rollout(s: <span class="tok-type">System</span>) {
  <span class="tok-kw">phase</span> dual_write; <span class="tok-kw">phase</span> backfill; <span class="tok-kw">phase</span> cutover;
  <span class="tok-kw">bridge</span> legacy_to_v2; <span class="tok-kw">max_steps</span> 3;
}</pre>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">SHIGURE ENGINE // SEC. 02 — AUTOMATIC PROBLEM COMPILER</span>
        <h2 style="color:#f4f7fa;">No manual solver wiring. One deterministic Rust binary.</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">Inspect Lean-Verified Theory (Formal/SHIGURE/) ↗</a>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:8px;">
      ArchSig compiles your Unified DSL into a <strong>Unified Architecture IR</strong>. The built-in Problem Compiler inspects types, coefficient rings, guards, and change counts, checks applicability bounds, and dispatches automatically to exact mathematical backends grounded in Lean-formalized <strong>AAT / SHIGURE</strong>.
    </p>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 01 // PARTIAL OBSERVATION LOGIC</span>
        <h3>3-Valued Kleene Evaluation &amp; MUS Triage</h3>
        <p>Evaluates invariants faithfully even when parts of a large codebase remain unobserved, and computes Minimal Unsatisfiable Subsets (MUS) when static analysis and LLM readings conflict.</p>
        <div class="engine-tags">
          <span class="engine-tag">Strong Kleene 3-Valued</span>
          <span class="engine-tag">MUS Conflict Ranking</span>
          <span class="engine-tag">archsig verify / triage</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 02 // EXACT LINEAR &amp; INTEGER ALGEBRA</span>
        <h3>Q / Fp RREF, Integer SNF / CRT &amp; Discrete Hodge</h3>
        <p>Solves exact rational and finite-field systems with zero floating-point drift, detects integer-only obstructions via Smith Normal Form and prime-power CRT, and bounds repair costs with Hodge–Laplacian harmonics.</p>
        <div class="engine-tags">
          <span class="engine-tag">Q / Fp RREF</span>
          <span class="engine-tag">Integer SNF &amp; CRT</span>
          <span class="engine-tag">Discrete Hodge Bounds</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 03 // ALGEBRAIC GEOMETRY CORE</span>
        <h3>Gröbner Bases, Syzygy, Artin &amp; Chevalley Images</h3>
        <p>Computes nonlinear polynomial invariants, Rabinowitsch refutations, syzygy modules, Artin quotients, Chevalley constructible images, and safe-state schemes directly over the architecture.</p>
        <div class="engine-tags">
          <span class="engine-tag">Gröbner &amp; Rabinowitsch</span>
          <span class="engine-tag">Syzygy &amp; Artin Quotients</span>
          <span class="engine-tag">Chevalley &amp; Safe-State</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 04 // GRAPHS, TRACES &amp; CONCURRENCY</span>
        <h3>Treewidth DP, Hankel Realization &amp; TLA+ Round-Trip</h3>
        <p>Accelerates bounded-treewidth dependency graphs via automatic treewidth DP, recovers minimal linear models from I/O traces via Hankel realization, and exports/ingests TLC model checks with provenance.</p>
        <div class="engine-tags">
          <span class="engine-tag">Auto Treewidth DP</span>
          <span class="engine-tag">Hankel Realization</span>
          <span class="engine-tag">TLA+ / TLC Round-Trip</span>
        </div>
      </div>
    </div>

    <div class="arch-dark-code" style="margin-top:24px;">
<span class="tok-muted">// 16 high-level commands — every command emits canonical JSON (archsig.response/1) + typed handles</span>
<span class="tok-kw">Setup &amp; SSOT (5)</span>      init · fmt · lock · record · status
<span class="tok-kw">Compute &amp; Verify (6)</span>  verify · solve · compose · triage · plan-obs · diff
<span class="tok-kw">Inspect &amp; Bridge (3)</span>  show · explain · tla (export / ingest)
<span class="tok-kw">Information (2)</span>       version · help
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">SSOT &amp; DISCIPLINE // SEC. 03 — NO MODEL DRIFT, NO GUESSING</span>
        <h2>Source code is the single source of truth. Every verdict records its proof_scope.</h2>
      </div>
      <span class="coord">4-STAGE FRESHNESS RECOVERY</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">SSOT LOCKING // ARCHSIG.LOCK</span>
        <h3>Human-Readable Anchors, CLI-Managed Hashes</h3>
        <p>Write <code>@ "src/billing.ts:1-4"</code> in <code>*.archmap</code>—never hand-compute hashes or byte offsets. <code>archsig lock</code> pins file SHA-256 digests and UTF-8 byte spans automatically, relocates pure line shifts (<code>lock --relocate</code>), and isolates content drift (<code>stale_content</code>) to affected Laws.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status --freshness</span>
          <span class="cmd-chip">lock --relocate</span>
          <span class="cmd-chip">diff --impact</span>
        </div>
      </div>
      <div class="cap-cell">
        <span class="coord">JUDGMENT DISCIPLINE // EXIT 0 · 1 · 2</span>
        <h3>Strict Three-Valued Verdicts</h3>
        <p><code>established</code> (exit 0) confirms all required Atoms and Laws with audit evidence. <code>refuted</code> (exit 1) cites exact 1-based source ranges. <code>undetermined</code> (exit 2) refuses to invent <code>0</code> or <code>false</code> when facts are missing or outside bounds, emitting minimal next slots via <code>plan-obs</code>.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">established · 0</span>
          <span class="cmd-chip">refuted · 1</span>
          <span class="cmd-chip">undetermined · 2</span>
        </div>
      </div>
    </div>

    <div class="arch-next-grid" style="margin-top:32px;">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 15 MIN</span>
        <h3>Quick Start Walkthrough →</h3>
        <p>Verify the release binary, run the 31-case smoke test, and execute the full billing repair cycle.</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>Bundled SKILLs &amp; Visualization →</h3>
        <p>Drive all 16 commands with AI coding agents and inspect Layer 1 + Layer 2+ HTML diagrams.</p>
      </a>
      <a class="arch-next-card" href="../docs/dsl/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>Unified DSL &amp; CLI Docs →</h3>
        <p>Full grammar, <code>archsig.response/1</code> JSON envelope schema, flags, and exit codes.</p>
      </a>
    </div>
  </div>
</section>
