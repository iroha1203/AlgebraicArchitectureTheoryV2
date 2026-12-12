---
layout: archsig.njk
lang: en
navSection: skills
docsLayout: false
title: "6 Bundled AI Agent SKILLs & Visualization — ArchSig v0.6.0"
description: "Drive all 16 ArchSig CLI commands with 6 bundled AI agent SKILLs—including archsig-visualize for standalone interactive Layer 1 code + Layer 2+ geometry HTML diagrams."
order: 204
llmsLabel: "ArchSig Bundled SKILLs (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">AI-NATIVE // 6 BUNDLED SKILLS</span>
      <span class="coord">CODEX · CLAUDE CODE · GENERIC AGENTS</span>
      <span class="coord">SHARED DISCIPLINE: SKILLS/_SHARED/</span>
    </div>
    <h1 class="arch-display">Hand your agent a PRD.<br><span class="arch-accent">Let SHIGURE compute the verdict.</span></h1>
    <p class="arch-manifesto-sub">
      ArchSig {{ site.archsigVersion }} ships <strong>6 ready-to-use AI agent SKILLs</strong> backed by a shared rule set (<code>skills/_shared/</code>).
      They keep test code out of observations, separate <code>static_analysis</code> from <code>llm_candidate</code> provenance, track code freshness via <code>archsig.lock</code>, and pause only at 4 explicit human decision gates.
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download {{ site.archsigVersion }} Bundle ↗</a>
      <a class="btn btn-arch-ghost" href="#visualize-spotlight">Inspect archsig-visualize →</a>
      <a class="btn btn-arch-ghost" href="../quickstart/">Quick Start (15 min)</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ROSTER // SEC. 01 — CHOOSE THE RIGHT SKILL</span>
        <h2>Six purpose-built SKILLs covering every stage of engineering.</h2>
      </div>
      <span class="coord">ALL 16 CLI COMMANDS · ZERO MANUAL SOLVER PICKING</span>
    </div>
    <div class="skill-grid">
      <div class="skill-card">
        <span class="coord">ADVISOR // READ-ONLY</span>
        <div class="skill-name">archsig-help</div>
        <p>Modifies no files. Ask <em>"Can ArchSig do X? Which SKILL, Law primitive, or command fits?"</em> and get a concrete plan before touching a workspace.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">version</span>
          <span class="cmd-chip">help</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">DAILY DEV // SPEC AUDIT</span>
        <div class="skill-name">archsig-spec-check</div>
        <p>Verify whether your repository conforms to a PRD, specification, architectural rule, or coding guideline—and plan minimal follow-up observations on gaps.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">init</span>
          <span class="cmd-chip">record</span>
          <span class="cmd-chip">verify</span>
          <span class="cmd-chip">plan-obs</span>
          <span class="cmd-chip">triage</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">PR REVIEW // EXISTING WORKSPACE</span>
        <div class="skill-name">archsig-diff-check</div>
        <p>Check a PR or local diff for Law regressions, freshness drift, and multi-PR merge safety. Stops and guides setup if no workspace exists yet.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status --freshness</span>
          <span class="cmd-chip">diff --impact</span>
          <span class="cmd-chip">lock</span>
          <span class="cmd-chip">compose --merge</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">REPAIR &amp; DESIGN // ARIADNE</span>
        <div class="skill-name">archsig-design-explore</div>
        <p>Search minimal repairs, compare Pareto design options, diagnose why constraints are unsatisfiable, test future-requirement resilience, and plan staged migrations.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">solve --optimize</span>
          <span class="cmd-chip">--diagnose</span>
          <span class="cmd-chip">--future-req</span>
          <span class="cmd-chip">verify --on</span>
        </div>
      </div>

      <div class="skill-card is-featured">
        <span class="coord" style="color:var(--seiji);">SPOTLIGHT // READ-ONLY VISUALIZATION</span>
        <div class="skill-name">archsig-visualize</div>
        <p>Turns your ArchSig workspace and source code into a single self-contained interactive HTML diagram pairing <strong>Layer 2+ geometry</strong> with <strong>Layer 1 code structure</strong>.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status</span>
          <span class="cmd-chip">verify</span>
          <span class="cmd-chip">show</span>
          <span class="cmd-chip">explain</span>
          <span class="cmd-chip">standalone HTML</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">INTEGRATED // ALL-IN-ONE</span>
        <div class="skill-name">archsig-observe</div>
        <p>Full 16-command workbench for modeling systems from scratch, bulk static-analyzer intake, service assembly, and bidirectional TLA+ (TLC) round-trips.</p>
        <div class="cmd-chips">
          <span class="cmd-chip">all 16 commands</span>
          <span class="cmd-chip">record --batch</span>
          <span class="cmd-chip">tla export/ingest</span>
        </div>
      </div>
    </div>
  </div>
</section>

<section id="visualize-spotlight" class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">SPOTLIGHT // SEC. 02 — ARCHSIG-VISUALIZE</span>
        <h2 style="color:#f4f7fa;">Layer 2+ Architectural Geometry ⇄ Layer 1 Concrete Code.</h2>
      </div>
      <span class="coord">SINGLE HTML FILE · ZERO EXTERNAL CDN · NON-DESTRUCTIVE</span>
    </div>
    <div class="viz-spotlight">
      <div>
        <p class="arch-manifesto-sub" style="margin-bottom:16px;">
          <code>archsig-visualize</code> helps you grasp both design and implementation without modifying source code or workspace models. Every output (<code>$ws/views/&lt;topic-slug&gt;.html</code>) bundles inline CSS, inline SVG, and inline vanilla JS—always pairing two bidirectionally linked layers:
        </p>
        <ul style="margin:0 0 18px; padding-left:18px; color:#b4c3d2; font-size:0.93rem; line-height:1.75;">
          <li><strong style="color:#f4f7fa;">Hover or click Layer 2+ geometry</strong> (tiers, walls/gates, invariant locks, violation cracks) to highlight the supporting Layer 1 classes, functions, and edges—and open real source snippets (<code>path:L1-L2</code>) in the Inspector Drawer.</li>
          <li><strong style="color:#f4f7fa;">Hover or click Layer 1 code</strong> (class/type diagrams, call graphs, module dependency maps) to highlight every architectural boundary and Law it participates in.</li>
          <li><strong style="color:#f4f7fa;">Honest traceability</strong>: 5–15 curated nodes per layer, a 2–4 step Guided Tour, and collapsible Law/ArchMap details. Unobserved (<code>missing</code>) regions are never painted green/"OK".</li>
        </ul>
        <div class="engine-tags">
          <span class="engine-tag">1. Scout First (Read-Only)</span>
          <span class="engine-tag">2. 2–3 Question Lens Pick</span>
          <span class="engine-tag">3. Curate &amp; Simplify</span>
          <span class="engine-tag">4. Standalone HTML</span>
          <span class="engine-tag">5. Caveats &amp; Drill-Down</span>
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
    <div class="arch-section-head">
      <div>
        <span class="coord">SETUP &amp; GOVERNANCE // SEC. 03 — INSTALL, BINARY RESOLUTION &amp; HUMANGATES</span>
        <h2>Drop into Codex or Claude Code—humans stay in control of 4 gates.</h2>
      </div>
      <span class="coord">PURE POSIX SH SMOKE TEST (31 CASES)</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">INSTALLATION // 3-STEP BINARY RESOLUTION</span>
        <h3>Copy <code>skills/_shared/</code> + <code>skills/archsig-*/</code></h3>
        <p>Place both directories side by side under <code>.codex/skills/</code>, <code>$CODEX_HOME/skills/</code>, or <code>.claude/skills/</code>. Each SKILL resolves the CLI strictly in order: (1) explicit path / <code>$ARCHSIG_BIN</code>, (2) bundle-relative <code>"$skill/../../bin/archsig"</code>, (3) <code>$PATH</code>, then verifies <code>archsig version</code>.</p>
<pre class="qs-code">sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke</pre>
      </div>
      <div class="cap-cell">
        <span class="coord">PROMPTING PATTERN // 4 EXPLICIT PARTS</span>
        <h3>Keep <code>--root</code> Separate from Writable <code>$work</code></h3>
        <p>Specify (1) target files at a fixed revision, (2) preserved <code>invariant required</code> rules, (3) permitted <code>change</code> scope (<code>fix</code> / <code>allow</code>), and (4) target goal (verify, solve, merge, visualize, or migrate).</p>
<pre class="qs-code">Use $archsig-observe with repo=/path/to/repo (--root) and work=/tmp/archsig-work.
Preserve: forbid Domain -&gt; Infra dependencies; keep fan-out within layer limits.
Allow: rerouting dependency edges (from stays fix). Run verify / triage / solve.</pre>
      </div>
    </div>

    <div class="arch-compare-wrap" style="margin-top:24px;">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>HumanGate Code</th>
            <th>When ArchSig Emits <code>action: "ask_human"</code></th>
            <th class="col-archsig">Human Decision Required</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><code>adopt_required_law</code></td>
            <td>Observed convention or optional hypothesis found</td>
            <td class="col-archsig">Promote into an enforced <code>invariant required</code> or leave advisory</td>
          </tr>
          <tr>
            <td><code>confirm_observation</code></td>
            <td>Conflicting readings or <code>llm_candidate</code> ambiguity</td>
            <td class="col-archsig">Confirm which reading matches the cited source lines</td>
          </tr>
          <tr>
            <td><code>review_constraints_or_scope</code></td>
            <td><code>refuted</code> (unsatisfiable) or bound / limit reached</td>
            <td class="col-archsig">Decide which invariant, edit scope, or compute bound to adjust</td>
          </tr>
          <tr>
            <td><code>choose_among_solutions</code></td>
            <td>Multiple valid candidate handles (<code>#0, #1, ...</code>)</td>
            <td class="col-archsig">Select the preferred repair, minimal scope, or next observation plan</td>
          </tr>
        </tbody>
      </table>
    </div>

    <div class="arch-next-grid" style="margin-top:32px;">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 15 MIN</span>
        <h3>Quick Start Walkthrough →</h3>
        <p>Verify the binary, run the 31-case smoke test, and execute the billing repair cycle.</p>
      </a>
      <a class="arch-next-card" href="../docs/tla/">
        <span class="coord">CONCURRENCY // TLC</span>
        <h3>TLA+ Bidirectional Bridge →</h3>
        <p>Export guarded operations to TLA+ and ingest TLC counterexamples via <code>archsig-observe</code>.</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>Practical Use Cases →</h3>
        <p>End-to-end playbooks across all 6 bundled SKILLs and 16 CLI commands.</p>
      </a>
    </div>
  </div>
</section>
