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
      The bottleneck in software engineering has shifted from <em>"how do we write this?"</em> to <em>"how do we know we haven't broken what must stay true?"</em>
      Manual line-by-line review no longer scales, and asking an LLM to eyeball invariants is still guessing.
      <strong>ArchSig</strong> separates reading code from checking rules—so you can compute architecture checks, repairs, and merge safety directly.
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="../architecture/">Inspect Unified DSL &amp; SHIGURE Engine →</a>
      <a class="btn btn-arch-ghost" href="../quickstart/">Run 15-Min Walkthrough</a>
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
        <span class="arch-stat-label">All you need to start with 6 bundled SKILLs</span>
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
        <h3>They see only syntax—never business intent.</h3>
        <p>Compilers, AST linters, and dependency checkers extract syntactic facts fast, yet they cannot express cross-service conservation laws, domain invariants, or whether two concurrent PRs silently break a billing rule.</p>
        <div class="trilemma-limit">Limit: Analyzes local syntax. Cannot compute architectural repairs or merge safety.</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">02 // STANDALONE LLM CODE REVIEWS</span>
        <h3>They read semantics—then guess the math.</h3>
        <p>LLMs excel at reading business intent across polyglot codebases, but delegating invariant verification and multi-PR conflict checks to probabilistic text generation misses subtle edge cases and produces uncheckable "looks good" verdicts.</p>
        <div class="trilemma-limit">Limit: Probabilistic intuition. No deterministic proof scope, no guaranteed obstruction detection.</div>
      </div>
      <div class="trilemma-card">
        <span class="trilemma-tag">03 // STANDALONE FORMAL MODELS</span>
        <h3>Rigorous on day one—drifted by sprint two.</h3>
        <p>Writing bespoke TLA+, Alloy, or per-project Lean proofs delivers deep rigor, yet separate hand-maintained models quietly diverge from production source code and carry steep authoring cost for daily feature work.</p>
        <div class="trilemma-limit">Limit: Model drift from real code. Separate spec maintenance outside the daily PR loop.</div>
      </div>
    </div>
    <div class="trilemma-break">
      <div>
        <span class="coord" style="color:var(--seiji-bright);">APPROACH // SEPARATION OF CONCERNS</span>
        <h3>ArchSig's answer: separate code reading from exact computation.</h3>
        <p>Let static analyzers (<code>static_analysis</code>) and AI coding agents via 6 bundled SKILLs (<code>llm_candidate</code>) read your real codebase—anchored to 1-based line ranges and guarded by <code>archsig.lock</code>. Then hand the observed Atoms and Laws to the <strong>Rust SHIGURE engine</strong> for deterministic verification, root-cause diagnosis, repair search, and multi-PR merge checks.</p>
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
        <h2 style="color:#f4f7fa;">Beyond checking pass/fail: make architecture computable.</h2>
      </div>
      <span class="coord">STRUCTURAL MECHANICS FOR SOFTWARE</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:20px;">
      Just as civil engineering relies on structural mechanics and control engineering relies on control theory, software architecture needs math that calculates directly over the design itself.
    </p>
    <div class="arch-essence-grid">
      <div class="arch-essence-card">
        <span class="coord">STATIC ANALYSIS</span>
        <strong>Analyzable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Makes source code syntax, types, and dependency graphs mechanically analyzable.</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">FORMAL METHODS (TLA+ / ALLOY)</span>
        <strong>Verifiable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Makes formal state-transition models and behavioral properties exhaustively verifiable.</p>
      </div>
      <div class="arch-essence-card">
        <span class="coord">LEAN THEOREM PROVING</span>
        <strong>Provable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#93a6b8;">Makes mathematical propositions rigorously provable inside a proof kernel.</p>
      </div>
      <div class="arch-essence-card is-archsig">
        <span class="coord" style="color:var(--seiji-bright);">SHIGURE ENGINE (ARCHSIG)</span>
        <strong>Computable</strong>
        <p style="margin:8px 0 0; font-size:0.84rem; color:#c8dae9;">Computes repairs, merge safety, blocking conflicts, and minimal next observations directly over the architecture.</p>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">MATRIX // SEC. 03 — SIDE-BY-SIDE COMPARISON</span>
        <h2>Same problem: concurrent AI agents modifying multiple services.</h2>
      </div>
      <span class="coord">SOURCE: WHY_ARCHSIG.MD</span>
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
            <td><strong>Mathematical foundation</strong></td>
            <td>Graph theory, abstract interpretation</td>
            <td>Mathematical logic, state transitions</td>
            <td>Dependent type theory</td>
            <td class="col-archsig">Algebraic geometry, sheaf theory, schemes, stacks</td>
          </tr>
          <tr>
            <td><strong>Core inputs</strong></td>
            <td>Source code</td>
            <td>Formal models</td>
            <td>Definitions &amp; propositions</td>
            <td class="col-archsig">Atom schemas, Laws, ArchMaps (+ <code>archsig.lock</code>)</td>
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
            <td><strong>Concurrent AI PR scenario</strong></td>
            <td>Type mismatches, dependency graphs, call sites</td>
            <td>Counterexample trace reaching an invalid state</td>
            <td>Proof that a law holds for every permitted op</td>
            <td class="col-archsig">Preservation conditions, merge composability, blocking obstructions, concrete repairs, and minimal next observations</td>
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
        <span class="coord">PROVENANCE &amp; BOUNDARIES // SEC. 04 — HONEST GUARANTEES</span>
        <h2 style="color:#f4f7fa;">Lean proves the math once. SHIGURE runs it every day.</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">Inspect AAT &amp; Lean Status ↗</a>
    </div>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">HOW LEAN AND SHIGURE WORK TOGETHER</span>
        <h3>Use proved general theory without writing per-project proofs</h3>
        <p>Writing bespoke Lean proofs for every repository does not fit daily feature work. Instead, we prove the general theorems of <strong>AAT / SHIGURE</strong> once in Lean (<code>Formal/SHIGURE/</code>) and implement them as fast, reusable algorithms inside the <strong>Rust SHIGURE engine</strong>—giving you exact results with inspectable <code>evidence</code>.</p>
        <div class="engine-tags">
          <span class="engine-tag">Lean: Theorem Correctness</span>
          <span class="engine-tag">Rust SHIGURE: Fast Exact Engine</span>
          <span class="engine-tag">archsig.lock: Code Freshness</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--yamabuki-bright);">CLAIM BOUNDARIES &amp; TOOL INTEGRATION</span>
        <h3>Keep guarantees separate—and never guess when data is missing</h3>
        <p><strong>Observation accuracy against source code</strong> (<code>archsig.lock</code>), <strong>Lean kernel theorem proofs</strong>, and <strong>Rust engine execution</strong> are three distinct guarantees and are never conflated. ArchSig works standalone with zero external dependencies, while also taking in <code>static_analysis</code> and <code>llm_candidate</code> observations upstream and round-tripping TLA+ (TLC) downstream. When facts are missing or out of scope, it returns <code>undetermined</code> instead of guessing.</p>
        <div class="engine-tags">
          <span class="engine-tag">No Silent 0/false Fill</span>
          <span class="engine-tag">proof_scope Tagged</span>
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
      <a class="btn btn-arch-primary" href="../quickstart/">Start 15-Min Walkthrough →</a>
    </div>
    <p style="max-width:72ch; color:var(--sumi-soft); margin:0 0 28px;">
      You do not need to know algebraic geometry or hand-write formal specifications to adopt ArchSig. Hand an existing repository and a single PRD or set of rules to your AI coding agent with the <strong>6 bundled SKILLs</strong>—it builds the schema, Laws, and ArchMap while the SHIGURE engine computes exact verdicts, minimal repairs, and next observations.
    </p>
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../architecture/">
        <span class="coord">NEXT // ARCHITECTURE</span>
        <h3>Unified DSL &amp; SHIGURE Engine →</h3>
        <p>See the architectural blueprint diagram, the 7 Law primitives with exact types, and the Rust solver backends.</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>Bundled SKILLs &amp; Visualization →</h3>
        <p>Pick the right SKILL for daily checks, PR diffs, design exploration, and Layer 1 + Layer 2+ HTML visualization.</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>Practical Use Cases →</h3>
        <p>Step-by-step engineering playbooks for multi-PR merges, conflict triage, and TLA+ round-tripping.</p>
      </a>
    </div>
  </div>
</section>
