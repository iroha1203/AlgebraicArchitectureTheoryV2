---
layout: archsig.njk
lang: en
navSection: why
docsLayout: false
title: "Why ArchSig? — Stop Guessing, Compute Your Architecture"
description: "AI writes code faster than humans can read it. See how ArchSig and the SHIGURE engine solve the limits of linters, LLM reviews, and drifting formal models."
order: 201
llmsLabel: "Why ArchSig (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">MANIFESTO // WHY ARCHSIG</span>
      <span class="coord">COMPUTATIONAL ENGINEERING FOR SOFTWARE ARCHITECTURE</span>
      <span class="coord">POWERED BY SHIGURE ENGINE</span>
    </div>
    <h1 class="arch-display">AI writes code faster than humans can read it.<br><span class="arch-accent">Stop guessing—compute your architecture.</span></h1>
    <p class="arch-manifesto-sub">
      The bottleneck has shifted from <em>"how do we write this?"</em> to <em>"how do we know we haven't broken what must stay true?"</em>
      <strong>ArchSig</strong> separates reading code from checking rules—so you can compute architecture checks, minimal repairs, and merge safety directly.
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="../quickstart/">5-Min Quick Start →</a>
      <a class="btn btn-arch-ghost" href="../architecture/">Inspect DSL &amp; SHIGURE Engine</a>
      <a class="btn btn-arch-ghost" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download {{ site.archsigVersion }} ↗</a>
    </div>
    <div class="arch-stat-row">
      <div class="arch-stat">
        <span class="arch-stat-val">0</span>
        <span class="arch-stat-label">External runtimes · single Rust binary</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">7</span>
        <span class="arch-stat-label">Orthogonal Law primitives in Unified DSL</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">3-Valued</span>
        <span class="arch-stat-label">established / refuted / undetermined</span>
      </div>
      <div class="arch-stat">
        <span class="arch-stat-val">1 PRD</span>
        <span class="arch-stat-label">All you need to start with 6 AI SKILLs</span>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">DIAGNOSIS // SEC. 01 — LIMITS OF EXISTING TOOLS</span>
        <h2>Why existing tools break down when AI speeds up coding.</h2>
      </div>
      <span class="coord">SYNTAX ≠ SEMANTICS ≠ PROOF</span>
    </div>
    <div class="trilemma-grid">
      <div class="trilemma-card">
        <span class="trilemma-tag">01 // STATIC LINTERS &amp; TYPE CHECKERS</span>
        <h3>They see syntax—never business intent.</h3>
        <p>Fast on types and imports, but blind to cross-service invariants or whether two concurrent PRs silently break a billing rule.</p>
        <div class="trilemma-limit">Limit: Local syntax only. No repair search or merge safety.</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">02 // STANDALONE LLM CODE REVIEWS</span>
        <h3>They read semantics—then guess the math.</h3>
        <p>Great at reading intent across languages, but probabilistic text generation misses edge cases and gives uncheckable "looks good" verdicts.</p>
        <div class="trilemma-limit">Limit: Non-deterministic guesses. No exact root-cause diagnosis.</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">03 // STANDALONE FORMAL MODELS</span>
        <h3>Rigorous on day one—drifted by sprint two.</h3>
        <p>Bespoke TLA+, Alloy, or per-project proofs carry high authoring cost and quietly diverge from production code.</p>
        <div class="trilemma-limit">Limit: Model drift outside the daily PR loop.</div>
      </div>
    </div>
    <div class="trilemma-break">
      <div>
        <span class="coord" style="color:var(--seiji-bright);">APPROACH // SEPARATION OF CONCERNS</span>
        <h3>ArchSig's answer: separate code reading from exact computation.</h3>
        <p>Let static analyzers and AI agents (via 6 bundled SKILLs) read your real code—anchored to line ranges and tracked by <code>archsig.lock</code>. Then hand the facts and Laws to the <strong>Rust SHIGURE engine</strong> for deterministic checks, repair search, and multi-PR merge safety.</p>
      </div>
      <div class="trilemma-split-box">
<span class="tok-muted">// Reading (pluggable, language-specific)</span>
Static Analyzers + AI SKILLs ──▶ <span class="tok-type">*.archmap</span> + <span class="tok-str">archsig.lock</span>

<span class="tok-muted">// Computation (deterministic Rust core)</span>
<span class="tok-type">*.atoms</span> + <span class="tok-type">*.law</span> + <span class="tok-type">*.archmap</span> ──▶ <span class="tok-kw">SHIGURE Engine</span>
  ├── <span class="tok-type">verify</span>   (3-valued verdict + evidence)
  ├── <span class="tok-type">solve</span>    (minimal repairs &amp; obstructions)
  ├── <span class="tok-type">compose</span>  (multi-PR merge &amp; migration)
  └── <span class="tok-type">plan-obs</span> (minimal next slots to inspect)
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">ESSENCE // SEC. 02 — WHAT EACH TECHNOLOGY MAKES POSSIBLE</span>
        <h2 style="color:#f4f7fa;">Beyond pass/fail: make architecture computable.</h2>
      </div>
      <span class="coord">STRUCTURAL MECHANICS FOR SOFTWARE</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:20px;">
      Just as civil engineering relies on structural mechanics, software architecture needs math that calculates directly over the design itself.
    </p>
    <div class="arch-essence-grid">
      <div class="arch-essence-card">
        <span class="coord">STATIC ANALYSIS</span>
        <strong>Analyzable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Extracts syntax, types, and dependency graphs mechanically.</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">FORMAL METHODS (TLA+ / ALLOY)</span>
        <strong>Verifiable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Exhaustively checks formal state-transition models.</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">LEAN THEOREM PROVING</span>
        <strong>Provable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Proves mathematical propositions inside a proof kernel.</p>
      </div>
      <div class="arch-essence-card is-archsig">
        <span class="coord" style="color:var(--seiji-bright);">SHIGURE ENGINE (ARCHSIG)</span>
        <strong>Computable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#c8dae9;">Computes repairs, merge safety, blocking conflicts, and next observations directly.</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">MATRIX // SEC. 03 — SIDE-BY-SIDE COMPARISON</span>
        <h2>Same scenario: concurrent AI agents modifying multiple services.</h2>
      </div>
      <span class="coord">4 APPROACHES COMPARED</span>
    </div>
    <div class="arch-compare-wrap">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>Dimension</th>
            <th>Static Analysis</th>
            <th>Formal Methods (TLA+, Alloy)</th>
            <th>Lean Theorem Proving</th>
            <th class="col-archsig">SHIGURE Engine (ArchSig)</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><strong>Primary target</strong></td>
            <td>Source code</td>
            <td>Formal specifications &amp; behavior</td>
            <td>Mathematical propositions</td>
            <td class="col-archsig">Software architecture</td>
          </tr>
          <tr>
            <td><strong>Core question</strong></td>
            <td>What is in the code?</td>
            <td>Does the property hold?</td>
            <td>Can this proposition be proved?</td>
            <td class="col-archsig">What structures, repairs, or merges are feasible?</td>
          </tr>
          <tr>
            <td><strong>Repair search</strong></td>
            <td>Analyzer-dependent</td>
            <td>Method-dependent</td>
            <td>Constructed case by case</td>
            <td class="col-archsig">Built-in exact computation (<code>archsig solve</code>)</td>
          </tr>
          <tr>
            <td><strong>Multi-PR composition</strong></td>
            <td>Limited</td>
            <td>Modeled case by case</td>
            <td>Constructed case by case</td>
            <td class="col-archsig">Built-in exact computation (<code>archsig compose</code>)</td>
          </tr>
          <tr>
            <td><strong>Observation sufficiency</strong></td>
            <td>Analyzer-dependent</td>
            <td>Formulated case by case</td>
            <td>Formulated case by case</td>
            <td class="col-archsig">Built-in computation (<code>archsig plan-obs</code>)</td>
          </tr>
          <tr>
            <td><strong>Concurrent AI PR output</strong></td>
            <td>Type mismatches &amp; call sites</td>
            <td>Counterexample execution trace</td>
            <td>Proof for permitted operations</td>
            <td class="col-archsig">Merge safety, blocking conflicts, concrete repairs, and minimal next checks</td>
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
        <span class="coord">GUARANTEES // SEC. 04 — HONEST BOUNDARIES</span>
        <h2 style="color:#f4f7fa;">Lean proves the math once. SHIGURE runs it every day.</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">Inspect AAT &amp; Lean Status ↗</a>
    </div>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">LEAN + RUST ENGINE</span>
        <h3>Proved general theory—no per-project proofs</h3>
        <p>We prove the general theorems of <strong>AAT / SHIGURE</strong> once in Lean and implement them as fast, reusable algorithms inside the <strong>Rust SHIGURE engine</strong>—giving you exact results with inspectable evidence.</p>
        <div class="engine-tags">
          <span class="engine-tag">Lean: Theorem Correctness</span>
          <span class="engine-tag">Rust: Fast Exact Engine</span>
          <span class="engine-tag">archsig.lock: Code Freshness</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--yamabuki-bright);">HONEST BOUNDARIES</span>
        <h3>Never conflate guarantees—never guess missing data</h3>
        <p>Code observation freshness, Lean theorem proofs, and Rust execution are kept strictly separate. ArchSig runs standalone, integrates with TLA+ (TLC) when needed, and returns <code>undetermined</code> instead of guessing when facts are missing.</p>
        <div class="engine-tags">
          <span class="engine-tag">No Silent 0/false Fill</span>
          <span class="engine-tag">Provenance Tracked</span>
          <span class="engine-tag">Pluggable TLA+ Hub</span>
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ADOPTION // SEC. 05 — ZERO MATH PREREQUISITE</span>
        <h2>All you need to start is a single PRD.</h2>
      </div>
      <a class="btn btn-arch-primary" href="../quickstart/">5-Min Quick Start →</a>
    </div>
    <p style="max-width:72ch; color:var(--sumi-soft); margin:0 0 28px;">
      You never need algebraic geometry or hand-written formal specs to adopt ArchSig. Hand your repo and a PRD to your AI agent with the <strong>6 bundled SKILLs</strong>—it builds the workspace while SHIGURE computes exact verdicts and repairs.
    </p>
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">NEXT // ARCHITECTURE</span>
        <h3>Unified DSL &amp; SHIGURE Engine →</h3>
        <p>Architecture blueprint diagram, 7 Law primitives, and Rust solver backends.</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>Bundled SKILLs &amp; Visualization →</h3>
        <p>Start in 30 seconds with Claude Code, Codex, or Cursor + interactive HTML diagrams.</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>Practical Use Cases →</h3>
        <p>Playbooks for spec checks, multi-PR merges, and TLA+ round-tripping.</p>
      </a>
    </div>
  </div>
</section>
