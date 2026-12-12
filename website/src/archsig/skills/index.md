---
layout: archsig.njk
lang: en
navSection: skills
docsLayout: false
title: "6 Bundled AI Agent SKILLs & Visualization — ArchSig v0.6.0"
description: "Install 6 ready-to-use ArchSig SKILLs into Claude Code, Codex, Cursor, or Antigravity—pick a goal, type one prompt, and verify specs, review PRs, compute fixes, or generate interactive HTML architecture diagrams."
order: 204
llmsLabel: "ArchSig Bundled SKILLs (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">AI-NATIVE // 6 BUNDLED SKILLS</span>
      <span class="coord">CLAUDE CODE · CODEX · CURSOR · ANTIGRAVITY</span>
      <span class="coord">READY IN 30 SECONDS</span>
    </div>
    <h1 class="arch-display">Hand your agent a PRD.<br><span class="arch-accent">Let SHIGURE compute the verdict.</span></h1>
    <p class="arch-manifesto-sub">
      Copy the bundled <code>skills/</code> folder into your AI coding agent, pick one of the 6 SKILLs for your task, and type a plain prompt.
      Your agent reads the codebase while the <strong>Rust SHIGURE engine</strong> computes exact verdicts, minimal repairs, and interactive diagrams—and <strong>never edits your code without asking you first</strong>.
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download {{ site.archsigVersion }} Bundle ↗</a>
      <a class="btn btn-arch-ghost" href="#skill-matrix">Pick a SKILL →</a>
      <a class="btn btn-arch-ghost" href="#visualize-spotlight">Inspect archsig-visualize</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">SETUP // SEC. 01 — START IN 30 SECONDS</span>
        <h2>Drop <code>skills/</code> into your AI agent and run your first prompt.</h2>
      </div>
      <span class="coord">ZERO MANUAL DSL WRITING</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">STEP 01 // INSTALL SKILLS</span>
        <h3>Copy <code>skills/_shared/</code> + <code>skills/archsig-*/</code></h3>
        <p>From the extracted <a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} bundle</a>, copy both folders into your agent's skills directory (<code>.claude/skills/</code>, <code>.codex/skills/</code>, Cursor, or Antigravity) and put <code>bin/archsig</code> on your <code>PATH</code>.</p>
<pre class="qs-code">cp -r /path/to/bundle/skills/_shared /path/to/bundle/skills/archsig-* .claude/skills/</pre>
      </div>
      <div class="cap-cell">
        <span class="coord">STEP 02 // TYPE A PROMPT</span>
        <h3>Point a SKILL at your repo and goal</h3>
        <p>Start with <code>$archsig-spec-check</code> on any PRD, architecture rule, or coding guideline. ArchSig keeps test code out of observations and pauses to ask you whenever a rule is ambiguous or multiple valid fixes exist.</p>
<pre class="qs-code">Use $archsig-spec-check on this repo against docs/prd.md.
Check for rule violations and show exact file and line numbers.</pre>
      </div>
    </div>
  </div>
</section>

<section id="skill-matrix" class="arch-light-band surface-arch-light" style="padding-top:0;">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ROSTER // SEC. 02 — PICK THE RIGHT SKILL</span>
        <h2>Six SKILLs mapped directly to your goal.</h2>
      </div>
      <span class="coord">GOAL → SKILL → PROMPT → OUTPUT</span>
    </div>

    <div class="arch-compare-wrap" style="margin-bottom:28px;">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>Your Goal</th>
            <th>SKILL</th>
            <th>Example Prompt You Literally Type</th>
            <th class="col-archsig">What You Get</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><strong>Not sure where to start</strong></td>
            <td><code>archsig-help</code></td>
            <td><code>$archsig-help Can ArchSig check our layer dependency rules?</code></td>
            <td class="col-archsig">Concrete plan &amp; right SKILL pick (read-only, touches no files)</td>
          </tr>
          <tr>
            <td><strong>Check code against a PRD</strong></td>
            <td><code>archsig-spec-check</code></td>
            <td><code>$archsig-spec-check Verify src/ against docs/billing-prd.md</code></td>
            <td class="col-archsig">Violations with exact line numbers + minimal next files to inspect</td>
          </tr>
          <tr>
            <td><strong>Review a PR before merge</strong></td>
            <td><code>archsig-diff-check</code></td>
            <td><code>$archsig-diff-check Check this branch for rule regressions and merge conflicts</code></td>
            <td class="col-archsig">Impact diff, stale-lock check, and multi-PR merge safety</td>
          </tr>
          <tr>
            <td><strong>Compute fixes or compare designs</strong></td>
            <td><code>archsig-design-explore</code></td>
            <td><code>$archsig-design-explore Find minimal repairs for the failing billing rule</code></td>
            <td class="col-archsig">Ranked repair options, root-cause diagnosis, and migration plans</td>
          </tr>
          <tr>
            <td><strong>Visualize architecture &amp; code</strong></td>
            <td><code>archsig-visualize</code></td>
            <td><code>$archsig-visualize Create an HTML diagram linking our layers to code</code></td>
            <td class="col-archsig">Single self-contained interactive HTML diagram (no CDN)</td>
          </tr>
          <tr>
            <td><strong>Full modeling &amp; TLA+</strong></td>
            <td><code>archsig-observe</code></td>
            <td><code>$archsig-observe Model our order state machine and export to TLA+</code></td>
            <td class="col-archsig">All 16 CLI commands, bulk analyzer import, and TLC round-trip</td>
          </tr>
        </tbody>
      </table>
    </div>

    <p style="max-width:74ch; color:var(--sumi-soft); font-size:0.92rem; margin:0;">
      <strong>Human-in-the-loop by default:</strong> ArchSig never edits your source code or promotes a new rule without asking you first. Whenever observations conflict, constraints are unsatisfiable, or multiple valid fixes exist, the SKILL pauses and asks for your decision.
    </p>
  </div>
</section>

<section id="visualize-spotlight" class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">SPOTLIGHT // SEC. 03 — ARCHSIG-VISUALIZE</span>
        <h2 style="color:#f4f7fa;">Layer 2+ Architectural Geometry ⇄ Layer 1 Concrete Code.</h2>
      </div>
      <span class="coord">SINGLE HTML FILE · ZERO EXTERNAL CDN · READ-ONLY</span>
    </div>
    <div class="viz-spotlight">
      <div>
        <p class="arch-manifesto-sub" style="margin-bottom:16px;">
          <code>archsig-visualize</code> turns your workspace and source code into one self-contained HTML file (<code>views/&lt;topic&gt;.html</code>) with inline SVG and vanilla JS—linking architectural rules directly to real code:
        </p>
        <ul style="margin:0 0 18px; padding-left:18px; color:#b4c3d2; font-size:0.93rem; line-height:1.75;">
          <li><strong style="color:#f4f7fa;">Click Layer 2+ geometry</strong> (tiers, boundaries, violation cracks) to highlight the supporting classes and open real code snippets (<code>path:L1-L2</code>) in the Inspector Drawer.</li>
          <li><strong style="color:#f4f7fa;">Click Layer 1 code</strong> (classes, call graphs, module edges) to see every architectural rule and boundary it participates in.</li>
          <li><strong style="color:#f4f7fa;">Zero guesswork</strong>: curated to 5–15 nodes per layer with a 2–4 step Guided Tour. Unobserved regions are never painted green/"OK".</li>
        </ul>
        <div class="engine-tags">
          <span class="engine-tag">Read-Only Scout</span>
          <span class="engine-tag">Guided Tour Built-In</span>
          <span class="engine-tag">Zero External CDN</span>
        </div>
      </div>
      <div class="blueprint-frame" style="margin-top:0;" role="img" aria-label="Bidirectional vertical link between Layer 2+ Architectural Geometry and Layer 1 Concrete Code Structure with Inspector Drawer">
        <svg viewBox="0 0 540 320" fill="none" xmlns="http://www.w3.org/2000/svg" style="min-width:0;">
          <rect x="14" y="14" width="512" height="114" fill="#101b22" stroke="#4fd1c5" stroke-width="1.5"/>
          <rect x="14" y="14" width="512" height="24" fill="#173437"/>
          <text x="26" y="30" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600">LAYER 2+ // ARCHITECTURAL GEOMETRY &amp; LAWS</text>
          <rect x="30" y="52" width="142" height="58" fill="#0b1117" stroke="#304152"/>
          <text x="42" y="75" fill="#f4f7fa" font-family="Inter, sans-serif" font-size="12" font-weight="600">Stacked Tiers</text>
          <text x="42" y="94" fill="#8fa3b5" font-family="IBM Plex Mono, monospace" font-size="10">Api · App · Domain</text>
          <rect x="192" y="52" width="152" height="58" fill="#0b1117" stroke="#4fd1c5"/>
          <text x="204" y="75" fill="#5eead4" font-family="Inter, sans-serif" font-size="12" font-weight="600">Boundary &amp; Locks</text>
          <text x="204" y="94" fill="#8fa3b5" font-family="IBM Plex Mono, monospace" font-size="10">invariant required</text>
          <rect x="364" y="52" width="146" height="58" fill="#1d1214" stroke="#f06a57"/>
          <text x="376" y="75" fill="#f06a57" font-family="Inter, sans-serif" font-size="12" font-weight="600">Violation Crack</text>
          <text x="376" y="94" fill="#d9a19a" font-family="IBM Plex Mono, monospace" font-size="10">Domain ↛ Infra</text>

          <!-- Bidirectional Vertical Link -->
          <line x1="270" y1="132" x2="270" y2="178" stroke="#ecc94b" stroke-width="1.8" stroke-dasharray="4 3"/>
          <polygon points="270,128 264,138 276,138" fill="#ecc94b"/>
          <polygon points="270,182 264,172 276,172" fill="#ecc94b"/>
          <rect x="132" y="144" width="276" height="22" fill="#080c10" stroke="#4a4022"/>
          <text x="270" y="159" text-anchor="middle" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10">Bidirectional Hover &amp; Click Linking</text>

          <rect x="14" y="186" width="512" height="120" fill="#0e141b" stroke="#304152" stroke-width="1.4"/>
          <rect x="14" y="186" width="512" height="24" fill="#16202a"/>
          <text x="26" y="202" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600">LAYER 1 // CONCRETE CODE STRUCTURE + INSPECTOR DRAWER</text>
          <rect x="30" y="224" width="218" height="66" fill="#080c10" stroke="#25303c"/>
          <text x="42" y="247" fill="#dce6ef" font-family="Inter, sans-serif" font-size="12" font-weight="600">Class · Call · Module Graph</text>
          <text x="42" y="266" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="10">OrderSvc → RepoAdapter</text>
          <text x="42" y="281" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="9.5">5–15 curated engineering nodes</text>
          <rect x="264" y="224" width="246" height="66" fill="#080c10" stroke="#4fd1c5"/>
          <text x="276" y="247" fill="#5eead4" font-family="Inter, sans-serif" font-size="12" font-weight="600">Inspector Drawer</text>
          <text x="276" y="266" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10">@ "src/billing.ts:1-4"</text>
          <text x="276" y="281" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="9.5">Real code snippet + ArchMap + Law</text>
        </svg>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 5 MIN</span>
        <h3>5-Min Quick Start →</h3>
        <p>Install the binary, catch a billing bug, compute the repair, and verify the fix.</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>Practical Use Cases →</h3>
        <p>End-to-end playbooks for spec audits, multi-PR merges, and staged migrations.</p>
      </a>
      <a class="arch-next-card" href="../docs/tla/">
        <span class="coord">CONCURRENCY // TLC</span>
        <h3>TLA+ Bidirectional Bridge →</h3>
        <p>Export guarded operations to TLA+ and ingest TLC counterexamples via <code>archsig-observe</code>.</p>
      </a>
    </div>
  </div>
</section>
