---
layout: archsig.njk
lang: en
navSection: quickstart
docsLayout: false
title: "Quick Start — See ArchSig Catch a Bug and Compute the Fix"
description: "In 5 minutes, experience ArchSig v0.6.0: refuse to guess on missing facts (undetermined + plan-obs), catch a cross-file bug with exact line ranges, and compute minimal repairs with solve --optimize."
order: 203
llmsLabel: "ArchSig Quick Start (EN)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">QUICK START // 5 MINUTES</span>
      <span class="coord">SINGLE RUST BINARY · ZERO RUNTIME</span>
      <span class="coord">UNDETERMINED → REFUTED → COMPUTED FIX</span>
    </div>
    <h1 class="arch-display">Don't just run commands.<br><span class="arch-accent">See architecture get computed.</span></h1>
    <p class="arch-manifesto-sub">
      In 5 minutes, you will walk through a real cross-file bug in a game's Season 2 mission reward system—watching ArchSig refuse to guess on unread files, pinpoint the exact violation across TypeScript and JSON, and compute the lowest-cost repair automatically.
    </p>

    <div class="verdict-strip" style="margin-top:20px; margin-bottom:28px;">
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>OUTCOME 01 · undetermined</span>
        <p><strong style="color:#f4f7fa;">Never guess on missing data.</strong> Run verification with half the codebase unread and let <code>plan-obs</code> tell you the exact file and field to inspect next.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>OUTCOME 02 · refuted</span>
        <p><strong style="color:#f4f7fa;">Catch what linters &amp; tests miss.</strong> Detect a cross-file invariant violation between TypeScript code and JSON config, anchored to exact 1-based line ranges.</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>OUTCOME 03 · solve --optimize</span>
        <p><strong style="color:#f4f7fa;">Compute the minimal repair.</strong> Let the SHIGURE engine calculate the lowest-cost edit that preserves fixed constraints—and verify it <em>before</em> touching code.</p>
      </div>
    </div>

    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">Download Prebuilt {{ site.archsigVersion }} ↗</a>
      <a class="btn btn-arch-ghost" href="#choose-lane">Start with AI SKILLs (2 min) ↓</a>
      <a class="btn btn-arch-ghost" href="#cli-story">Hands-on CLI Story (5 min) ↓</a>
    </div>
  </div>
</section>

<section id="choose-lane" class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ENTRY LANES // SEC. 01 — PICK YOUR PATH</span>
        <h2>Two ways in: 2 minutes with AI SKILLs, or 5 minutes hands-on.</h2>
      </div>
      <span class="coord">NO EXTERNAL RUNTIME REQUIRED</span>
    </div>

    <div class="cap-grid">
      <div class="cap-cell" style="border-top:3px solid var(--seiji);">
        <span class="coord" style="color:var(--seiji);">FASTEST LANE // 2 MINUTES (RECOMMENDED FOR REAL REPOS)</span>
        <h3>Drive ArchSig from 1 PRD with AI SKILLs</h3>
        <p>On a real repository, <strong>you never write DSL files by hand</strong>. Drop the bundled <code>skills/</code> folder into Claude Code, Codex, Cursor, or Antigravity, hand your agent a PRD or design rule, and run <code>$archsig-spec-check</code>.</p>
<pre class="qs-code"><span class="tok-muted"># 1. Extract the v0.6.0 bundle &amp; copy skills into your agent</span>
cp -r /path/to/bundle/skills/_shared /path/to/bundle/skills/archsig-* .claude/skills/

<span class="tok-muted"># 2. Prompt your agent in plain English</span>
$archsig-spec-check Check src/ against docs/prd.md.
Report every violation with exact file line numbers.</pre>
        <div style="margin-top:14px; padding:12px 14px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.86rem; color:var(--kurotetsu);">
          <strong>What you achieve:</strong> Your AI reads the code; the Rust SHIGURE engine does the exact math—no hallucinated passes and no unapproved edits.
        </div>
        <div class="pane-actions" style="margin-top:14px;">
          <a class="btn btn-arch-primary" href="../skills/">Set Up the 6 Bundled SKILLs →</a>
        </div>
      </div>

      <div class="cap-cell">
        <span class="coord">HANDS-ON CLI LANE // 5 MINUTES (STORY WALKTHROUGH)</span>
        <h3>Feel how SHIGURE thinks in <code>/tmp/demo-archsig</code></h3>
        <p>Want to see <code>undetermined</code>, <code>plan-obs</code>, <code>refuted</code>, and <code>solve --optimize</code> directly in your terminal? Put <code>bin/archsig</code> on your <code>PATH</code> (or build from source) and confirm it runs:</p>
<pre class="qs-code"><span class="tok-muted"># Verify prebuilt binary (or build from source with cargo)</span>
archsig version
<span class="tok-muted"># Building from source:</span>
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</pre>
        <div style="margin-top:14px; padding:12px 14px; background:var(--concrete); border-left:3px solid var(--kurotetsu); font-size:0.86rem; color:var(--kurotetsu);">
          <strong>What you achieve:</strong> A complete 4-act detective story below—from partial code reading to a machine-verified minimal repair.
        </div>
        <p style="margin-top:12px; margin-bottom:0; font-size:0.84rem; color:var(--sumi-soft);">Need checksum verification or platform notes? See <a href="../docs/troubleshooting/">Troubleshooting</a>.</p>
      </div>
    </div>
  </div>
</section>

<section id="cli-story" class="arch-light-band surface-arch-light" style="padding-top:0;">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">HANDS-ON STORY // SEC. 02 — THE SEASON 2 MISSION REWARD INCIDENT</span>
        <h2>One bug split across TypeScript &amp; JSON. Four acts to catch and fix it.</h2>
      </div>
      <span class="coord">SELF-CONTAINED IN /TMP/DEMO-ARCHSIG</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">SETUP // 1 MIN</span>
          <h3>Create the 2-File Game Project &amp; 1 Design Law</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">The Situation:</strong> A game's Season 2 update defines Tutorial mission rewards in TypeScript (<code>src/missions.ts</code>: <code>base = 60</code>, <code>bonus = 90</code>) while the tier budget lives in JSON (<code>config/season2.json</code>: <code>tutorial_budget = 100</code>). Both files are syntactically valid, so TypeScript and JSON linters report zero errors—yet <code>60 + 90 != 100</code> breaks the game economy. Let's encode that budget rule as one Law where tweaking seasonal <code>bonus</code> is cheap (<code>cost 1</code>) and changing core <code>base</code> is expensive (<code>cost 3</code>):</p>
<pre class="qs-code">mkdir -p /tmp/demo-archsig/src /tmp/demo-archsig/config &amp;&amp; cd /tmp/demo-archsig

cat &lt;&lt;'EOF' &gt; src/missions.ts
export const tutorialMission = {
  base: 60,   // core balance table (expensive to touch)
  bonus: 90,  // Season 2 promo bonus (cheap to adjust)
};
EOF

cat &lt;&lt;'EOF' &gt; config/season2.json
{
  "tutorial_budget": 100
}
EOF

archsig init --name MissionDemo --root .

cat &lt;&lt;'EOF' &gt; schemas/mission.atoms
schema MissionSchema version 1 {
  entity Mission "season mission reward" {
    base: Q "core base reward";
    bonus: Q "season promo bonus";
    budget: Q "tier reward budget from config";
  }
}
EOF

cat &lt;&lt;'EOF' &gt; laws/mission.law
law MissionRules using MissionSchema {
  invariant required budget_balanced(m: Mission) {
    m.base + m.bonus == m.budget and m.base &gt;= 0 and m.bonus &gt;= 0
  }
  change rebalance_reward(m: Mission, db: Q, dn: Q) {
    fix m.budget;
    allow m.bonus = m.bonus + dn cost 1;
    allow m.base  = m.base  + db cost 3;
  }
}
EOF

cat &lt;&lt;'EOF' &gt; maps/mission.archmap
archmap MissionObs using MissionSchema {}
EOF

cat &lt;&lt;'EOF' &gt; archsig.workspace
workspace MissionDemo {
  root ".";
  schemas ["schemas/mission.atoms"];
  laws ["laws/mission.law"];
  maps ["maps/mission.archmap"];
}
EOF</pre>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">ACT 01 // UNDETERMINED</span>
          <h3>Run Verification with Half the Codebase Unread — Watch ArchSig Refuse to Guess</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">The Situation:</strong> Suppose you have only read <code>src/missions.ts</code> so far and have <em>not</em> opened <code>config/season2.json</code> yet. Record only what you know in snapshot <code>v1</code>, run <code>verify</code>, and pass the returned handle to <code>plan-obs</code>:</p>
<pre class="qs-code">archsig record --map maps/mission.archmap --snapshot v1 \
  --origin obs_ts --mode observed --via static_analysis --at src/missions.ts:1-4 \
  --subject m_intro:Mission --set base=60 --set bonus=90

archsig verify --snapshot v1 -H</pre>
<pre class="qs-code" style="margin-top:8px; border-left:3px solid var(--yamabuki-bright);"><span class="tok-str">[UNDETERMINED]</span> verify (h_ver_...) — <span class="tok-str">exit 2</span>
Summary: invariant `MissionRules.budget_balanced` is undetermined on `v1` (missing_slots: m_intro.budget)
Next Actions: run `archsig plan-obs --from h_ver_...` to compute the minimal next observation</pre>
<pre class="qs-code" style="margin-top:8px;">archsig plan-obs --from &lt;h_ver_...&gt; -H
<span class="tok-type">[ESTABLISHED]</span> plan-obs — exit 0
Next observation needed: <span class="tok-str">m_intro.budget</span>  (1 missing slot settles the verdict)</pre>
        <div style="margin-top:16px; padding:14px 18px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.9rem; color:var(--kurotetsu);">
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">WHAT YOU JUST ACHIEVED</strong>
          Normal scripts default missing values to <code>0</code>, and LLMs often guess when context is incomplete. ArchSig returned <strong><code>undetermined</code> (exit 2)</strong> and computed the exact single missing fact (<code>m_intro.budget</code>) needed to settle the rule—proving you can verify large repositories incrementally without reading everything upfront.
        </div>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">ACT 02 // REFUTED</span>
          <h3>Record the Missing JSON Config — Catch the Cross-File Bug with Exact Line Numbers</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">The Situation:</strong> Following <code>plan-obs</code>, you inspect <code>config/season2.json</code>, find <code>"tutorial_budget": 100</code>, and extend <code>v1</code> into <code>v2</code> (no need to re-record <code>src/missions.ts</code>). Now re-run <code>verify</code>:</p>
<pre class="qs-code">archsig record --map maps/mission.archmap --snapshot v2 --extends v1 \
  --origin obs_cfg --mode observed --via static_analysis --at config/season2.json:1-3 \
  --subject m_intro:Mission --set budget=100

archsig verify --snapshot v2 -H</pre>
<pre class="qs-code" style="margin-top:8px; border-left:3px solid var(--shu-bright);"><span class="tok-err">[REFUTED]</span> verify (h_ver_...) — <span class="tok-err">exit 1</span>
Summary: 1 invariant violation(s) found on snapshot `v2`: invariant `MissionRules.budget_balanced` violated at m=@v2/m_intro

Findings (1):
  1. [violation / blocking] invariant `MissionRules.budget_balanced` violated at m=@v2/m_intro (invariant_violated)
     at <span class="tok-str">src/missions.ts:1-4</span> [observed / static_analysis]
     at <span class="tok-str">config/season2.json:1-3</span> [observed / static_analysis]</pre>
        <div style="margin-top:16px; padding:14px 18px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.9rem; color:var(--kurotetsu);">
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">WHAT YOU JUST ACHIEVED</strong>
          TypeScript compiled cleanly and the JSON was valid—yet the cross-file economy rule was broken (<code>60 + 90 != 100</code>). ArchSig caught the violation across language boundaries and pinned the evidence to exact 1-based line ranges in both files, with <code>archsig.lock</code> tracking file hashes automatically.
        </div>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">ACT 03 // COMPUTED FIX</span>
          <h3>Let SHIGURE Compute the Lowest-Cost Repair — and Verify It Before Editing Code</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">The Situation:</strong> You must keep <code>budget = 100</code> fixed. Instead of guessing which field to edit, ask the SHIGURE engine to optimize for minimal edit scope and lowest cost (<code>--optimize scope,cost</code>):</p>
<pre class="qs-code">archsig solve --change MissionRules.rebalance_reward --snapshot v2 --optimize scope,cost -H</pre>
<pre class="qs-code" style="margin-top:8px; border-left:3px solid var(--seiji-bright);"><span class="tok-type">[ESTABLISHED]</span> solve (h_sol_...) — <span class="tok-type">exit 0</span>
Candidates (2):
  <span class="tok-type">#0: [repair] m_intro.bonus=40</span> (dn=-50, cost=1)   <span class="tok-muted">&lt;-- minimal scope &amp; lowest cost (base untouched)</span>
  #1: [repair] m_intro.base=10  (db=-50, cost=3)   <span class="tok-muted">&lt;-- touches core balance table</span></pre>
        <p style="margin-top:14px;">Pre-verify candidate <code>#0</code> <em>before</em> editing a single line of code, then apply <code>bonus: 40</code> to <code>src/missions.ts</code>, record <code>v3</code>, and confirm the fix with <code>diff</code>:</p>
<pre class="qs-code"><span class="tok-muted"># 1. Pre-verify candidate #0 mathematically before editing code -&gt; exit 0</span>
archsig verify --on &lt;h_sol_...&gt;#0 -H

<span class="tok-muted"># 2. Apply bonus: 40 to src/missions.ts, record v3, and confirm invariant_fixed</span>
cat &lt;&lt;'EOF' &gt; src/missions.ts
export const tutorialMission = {
  base: 60,
  bonus: 40,  // repaired per SHIGURE candidate #0 (cost=1)
};
EOF

archsig record --map maps/mission.archmap --snapshot v3 --extends v2 \
  --origin obs_ts_v3 --mode observed --via static_analysis --at src/missions.ts:1-4 \
  --subject m_intro:Mission --set bonus=40

archsig verify --snapshot v3 -H   <span class="tok-type"># exit 0 ([ESTABLISHED])</span>
archsig diff v2 v3 -H             <span class="tok-type"># confirms invariant_fixed</span></pre>
        <div style="margin-top:16px; padding:14px 18px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.9rem; color:var(--kurotetsu);">
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">WHAT YOU JUST ACHIEVED</strong>
          Instead of a linter stopping at an error message or an LLM proposing a risky guess, SHIGURE <strong>computed the exact solution space</strong>, ranked repairs by edit scope and cost (<code>#0: bonus=40, cost=1</code>), let you prove the fix before touching code (<code>verify --on</code>), and verified <code>invariant_fixed</code> after the edit.
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">WHERE THIS SCALES // SEC. 03 — SAME ENGINE, BIGGER PROBLEMS</span>
        <h2 style="color:#f4f7fa;">You just experienced all 3 verdicts. Now scale to real repos.</h2>
      </div>
      <span class="coord">-H FOR HUMANS · JSON FOR CI &amp; AI</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:18px;">
      On the exact same Unified DSL and SHIGURE engine, you can prove an internal data-layout refactor keeps a public client API unchanged (<code>compose --internal-replace</code>), check whether parallel PRs break on merge (<code>compose --merge</code>), or run all 31 bundled scenario checks in one command:
    </p>
<pre class="qs-code" style="margin-top:0; margin-bottom:24px;"><span class="tok-muted"># Run all 31 bundled scenario cases (UC-1..UC-10 + negatives) in an isolated temp dir</span>
sh skills/_shared/scripts/verify-assets.sh ./bin/archsig /tmp/archsig-smoke
<span class="tok-type"># -&gt; ALL CHECKS PASSED (31 cases)</span></pre>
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
        <p>Drop ArchSig into Claude Code, Codex, Cursor, or Antigravity and start from 1 PRD.</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">PRACTICAL PLAYBOOKS</span>
        <h3>11 Real-World Use Cases →</h3>
        <p>Multi-PR merge checks, internal API-preserving refactors, conflict triage, and TLA+ bridging.</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16-Command Reference →</h3>
        <p>All commands, flags, handle chaining, JSON output format, and exit codes.</p>
      </a>
    </div>
  </div>
</section>
