---
layout: archsig.njk
lang: ja
navSection: quickstart
docsLayout: false
title: "クイックスタート — 5 分で体感する「計算できる設計」"
description: "ArchSig v0.6.0 を 5 分で体感。未観測に対する undetermined と観測計画（plan-obs）、ファイル横断バグの行番号つき検出、SHIGURE エンジンによる最小修復計算（solve --optimize）までをストーリー形式で体験します。"
order: 253
llmsLabel: "ArchSig Quick Start (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">QUICK START // 5 分</span>
      <span class="coord">単体 RUST バイナリ · 外部ランタイム不要</span>
      <span class="coord">UNDETERMINED → REFUTED → 最小修復計算</span>
    </div>
    <h1 class="arch-display arch-display-ja">コマンドを流すだけで終わらない。<br><span class="arch-accent">5 分で「計算できる設計」を体感する。</span></h1>
    <p class="arch-manifesto-sub">
      ゲームのシーズン 2 ミッション報酬バグを題材に、5 分で 3 つの体験を一気に通します。未読ファイルがあっても推測せず次の一手を示し、TypeScript と JSON をまたぐ違反を行番号つきで突き止め、SHIGURE エンジンが最小コストの修正案を自動計算するまでを確かめます。
    </p>

    <div class="verdict-strip" style="margin-top:20px; margin-bottom:28px;">
      <div class="verdict-card">
        <span class="status-pill status-undetermined"><span class="status-dot"></span>達成 01 · undetermined</span>
        <p><strong style="color:#f4f7fa;">未観測を推測で埋めない。</strong>コードの一部しか読んでいない状態で検証し、<code>plan-obs</code> が「次に読むべき 1 項目」をピンポイントで示す体験。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-violated"><span class="status-dot"></span>達成 02 · refuted</span>
        <p><strong style="color:#f4f7fa;">Linter が見逃す横断バグを捕まえる。</strong>TypeScript コードと JSON 設定の食い違いを、両ファイルの 1-based 行範囲つきで検出する体験。</p>
      </div>
      <div class="verdict-card">
        <span class="status-pill status-verified"><span class="status-dot"></span>達成 03 · solve --optimize</span>
        <p><strong style="color:#f4f7fa;">最小コストの修復案を計算する。</strong>固定制約を守ったまま SHIGURE エンジンが最小変更案を算出し、コードを直す<em>前</em>に正しさを検算する体験。</p>
      </div>
    </div>

    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バイナリをダウンロード ↗</a>
      <a class="btn btn-arch-ghost" href="#choose-lane">最短：AI SKILL で始める（2 分）↓</a>
      <a class="btn btn-arch-ghost" href="#cli-story">CLI ストーリー体験（5 分）↓</a>
    </div>
  </div>
</section>

<section id="choose-lane" class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ENTRY LANES // SEC. 01 — 2 つの入口</span>
        <h2>実リポジトリなら AI SKILL で 2 分。仕組みを体感するなら CLI で 5 分。</h2>
      </div>
      <span class="coord">外部ランタイム不要</span>
    </div>

    <div class="cap-grid">
      <div class="cap-cell" style="border-top:3px solid var(--seiji);">
        <span class="coord" style="color:var(--seiji);">最短レーン // 2 分（実プロジェクトにおすすめ）</span>
        <h3>PRD 1 枚＋同梱 AI SKILL で DSL 手書きゼロ</h3>
        <p>実リポジトリで <strong>DSL を手書きする必要はありません</strong>。同梱の <code>skills/</code> を Claude Code・Codex・Cursor・Antigravity へ配置し、PRD や設計規約を渡して <code>$archsig-spec-check</code> を実行するだけです。</p>
<pre class="qs-code"><span class="tok-muted"># 1. v0.6.0 バンドルを展開し、skills/ をエージェントへコピー</span>
cp -r /path/to/bundle/skills/_shared /path/to/bundle/skills/archsig-* .claude/skills/

<span class="tok-muted"># 2. 普通の日本語でプロンプトを打つ</span>
$archsig-spec-check で src/ を docs/prd.md と照合して。
違反があれば該当ファイルと行番号を教えて。</pre>
        <div style="margin-top:14px; padding:12px 14px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.86rem; color:var(--kurotetsu);">
          <strong>達成できること：</strong>コード読解は AI、厳密な判定は Rust 製 SHIGURE エンジンが分業。推測による見逃しも勝手なコード改変も起きません。
        </div>
        <div class="pane-actions" style="margin-top:14px;">
          <a class="btn btn-arch-primary" href="../skills/">同梱 AI SKILL 6 本をセットアップ →</a>
        </div>
      </div>

      <div class="cap-cell">
        <span class="coord">CLI 体験レーン // 5 分（ストーリー形式ウォークスルー）</span>
        <h3><code>/tmp/demo-archsig</code> で SHIGURE の計算を直接見る</h3>
        <p><code>undetermined</code> → <code>plan-obs</code> → <code>refuted</code> → <code>solve --optimize</code> の流れを自分のターミナルで体感したい方は、<code>bin/archsig</code> に <code>PATH</code> を通して動作確認します。</p>
<pre class="qs-code"><span class="tok-muted"># ビルド済みバイナリを確認（ソースからビルドしても可）</span>
archsig version
<span class="tok-muted"># ソースからビルドする場合:</span>
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked</pre>
        <div style="margin-top:14px; padding:12px 14px; background:var(--concrete); border-left:3px solid var(--kurotetsu); font-size:0.86rem; color:var(--kurotetsu);">
          <strong>達成できること：</strong>下の 4 幕ストーリーを通じて、未観測からの探索・横断バグ検出・最小修復の自動計算までを自分の手で再現できます。
        </div>
        <p style="margin-top:12px; margin-bottom:0; font-size:0.84rem; color:var(--sumi-soft);">リリースバンドルの検証手順や診断コマンドは <a href="../docs/troubleshooting/">トラブルシューティング</a> を参照してください。</p>
      </div>
    </div>
  </div>
</section>

<section id="cli-story" class="arch-light-band surface-arch-light" style="padding-top:0;">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">HANDS-ON STORY // SEC. 02 — シーズン 2 ミッション報酬インシデント</span>
        <h2>TypeScript と JSON にまたがるバグを、4 幕で突き止めて直す。</h2>
      </div>
      <span class="coord">/TMP/DEMO-ARCHSIG で完結</span>
    </div>

    <div class="qs-steps">
      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">準備 // 1 分</span>
          <h3>2 ファイル構成のゲーム題材と Law 1 本を用意する</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">状況：</strong>ゲームのシーズン 2 更新で、チュートリアル報酬の実装は TypeScript（<code>src/missions.ts</code>：基本報酬 <code>base = 60</code>、シーズン加算 <code>bonus = 90</code>）、予算上限は JSON（<code>config/season2.json</code>：<code>tutorial_budget = 100</code>）に分かれています。どちらも構文エラーはないため型チェッカも JSON Linter も素通りしますが、合計 <code>150 != 100</code> で経済バランスが壊れています。季節限定の <code>bonus</code> 調整は低コスト（<code>cost 1</code>）、基礎テーブルに響く <code>base</code> 変更は高コスト（<code>cost 3</code>）として 1 本の Law に宣言します。</p>
<pre class="qs-code">mkdir -p /tmp/demo-archsig/src /tmp/demo-archsig/config &amp;&amp; cd /tmp/demo-archsig

cat &lt;&lt;'EOF' &gt; src/missions.ts
export const tutorialMission = {
  base: 60,   // 基礎バランス（変更コスト高）
  bonus: 90,  // シーズン2加算（変更コスト低）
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
          <span class="qs-step-num">第 1 幕 // UNDETERMINED</span>
          <h3>半分しか読んでいない状態で検証する — 推測せず次の一手を出させる</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">状況：</strong>まだ <code>src/missions.ts</code> だけを読み、<code>config/season2.json</code> は開いていない状態だとします。わかっている事実だけをスナップショット <code>v1</code> に記録して <code>verify</code> を叩き、返ってきたハンドルを <code>plan-obs</code> へ渡します。</p>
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
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">ここで達成したこと</strong>
          通常のスクリプトは未設定値を黙って <code>0</code> とみなし、LLM は情報不足のまま推測で答えてしまいます。ArchSig は <strong><code>undetermined</code>（exit 2）</strong> を返し、「次に <code>m_intro.budget</code> だけ確認すれば結論が確定する」と最小の調査範囲を計算しました。大規模コードベースでも全部読み切る前に検証を始められます。
        </div>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">第 2 幕 // REFUTED</span>
          <h3>不足していた JSON 設定を記録 — ファイル横断バグを行番号つきで検出</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">状況：</strong><code>plan-obs</code> の指示どおり <code>config/season2.json</code> を開くと <code>"tutorial_budget": 100</code> が見つかりました。<code>--extends v1</code> でその 1 事実だけを追加記録して <code>v2</code> を作り、再検証します。</p>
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
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">ここで達成したこと</strong>
          TypeScript 単体でも JSON 単体でも通ってしまう「言語・ファイル横断の仕様違反（<code>60 + 90 != 100</code>）」を検出し、両ファイルの 1-based 行範囲つきで根拠を固定しました。同時に <code>archsig.lock</code> がファイルハッシュを自動記録し、以後のコード編集によるズレも追跡します。
        </div>
      </div>

      <div class="qs-step">
        <div class="qs-step-head">
          <span class="qs-step-num">第 3 幕 // 最小修復計算</span>
          <h3>SHIGURE に最小コストの修復案を計算させ、編集前に検算して直す</h3>
        </div>
        <p><strong style="color:var(--kurotetsu);">状況：</strong>予算 <code>budget = 100</code> は固定（<code>fix m.budget</code>）です。勘で値をいじる代わりに、SHIGURE エンジンへ変更範囲とコストを最小化する修復案を計算させます（<code>--optimize scope,cost</code>）。</p>
<pre class="qs-code">archsig solve --change MissionRules.rebalance_reward --snapshot v2 --optimize scope,cost -H</pre>
<pre class="qs-code" style="margin-top:8px; border-left:3px solid var(--seiji-bright);"><span class="tok-type">[ESTABLISHED]</span> solve (h_sol_...) — <span class="tok-type">exit 0</span>
Candidates (2):
  <span class="tok-type">#0: [repair] m_intro.bonus=40</span> (dn=-50, cost=1)   <span class="tok-muted">&lt;-- 最小変更範囲＆最小コスト（base 無変更）</span>
  #1: [repair] m_intro.base=10  (db=-50, cost=3)   <span class="tok-muted">&lt;-- 基礎バランスへ影響する案</span></pre>
        <p style="margin-top:14px;">実コードを 1 行も触る<em>前</em>に候補 <code>#0</code> を <code>verify --on</code> で検算し、<code>src/missions.ts</code> を <code>bonus: 40</code> へ修正、<code>v3</code> を記録して <code>diff</code> で解消を確認します。</p>
<pre class="qs-code"><span class="tok-muted"># 1. コードを編集する前に、候補 #0 が全ルールを満たすことを検算 -&gt; exit 0</span>
archsig verify --on &lt;h_sol_...&gt;#0 -H

<span class="tok-muted"># 2. src/missions.ts を bonus: 40 に修正し、v3 を記録して invariant_fixed を確認</span>
cat &lt;&lt;'EOF' &gt; src/missions.ts
export const tutorialMission = {
  base: 60,
  bonus: 40,  // SHIGURE 候補 #0（cost=1）で修復
};
EOF

archsig record --map maps/mission.archmap --snapshot v3 --extends v2 \
  --origin obs_ts_v3 --mode observed --via static_analysis --at src/missions.ts:1-4 \
  --subject m_intro:Mission --set bonus=40

archsig verify --snapshot v3 -H   <span class="tok-type"># exit 0（[ESTABLISHED]）</span>
archsig diff v2 v3 -H             <span class="tok-type"># invariant_fixed を確認</span></pre>
        <div style="margin-top:16px; padding:14px 18px; background:rgba(31, 122, 110, 0.08); border-left:3px solid var(--seiji); font-size:0.9rem; color:var(--kurotetsu);">
          <strong style="display:block; font-family:var(--font-mono); font-size:0.74rem; letter-spacing:0.06em; text-transform:uppercase; color:var(--seiji); margin-bottom:4px;">ここで達成したこと</strong>
          エラーを出して終わりの Linter や、当てずっぽうのパッチを出す LLM とは異なり、SHIGURE エンジンが<strong>解空間を計算して変更範囲・コスト順に候補を提示</strong>し（<code>#0: bonus=40, cost=1</code>）、編集前の事前検算（<code>verify --on</code>）から修正後の解消確認（<code>invariant_fixed</code>）までを一貫して完了しました。
        </div>
      </div>
    </div>
  </div>
</section>

<section class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">WHERE THIS SCALES // SEC. 03 — 同じエンジンで実務課題へ</span>
        <h2 style="color:#f4f7fa;">3 つの判定をすべて体験しました。次は実務シナリオへ。</h2>
      </div>
      <span class="coord">人間向けは -H · CI / AI 向けは JSON</span>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:18px;">
      いま使ったのとまったく同じ統一 DSL と SHIGURE エンジンの上で、公開 API を保ったまま内部データ構造を差し替えられるかの証明（<code>compose --internal-replace</code>）や、並列 PR の合流衝突検査（<code>compose --merge</code>）までそのまま動きます。同梱の 31 シナリオを一括検証することもできます。
    </p>
<pre class="qs-code" style="margin-top:0; margin-bottom:24px;"><span class="tok-muted"># 同梱の実践シナリオアセット（全 31 ケース）を一時ディレクトリで一括検証</span>
sh skills/_shared/scripts/verify-assets.sh ./bin/archsig /tmp/archsig-smoke
<span class="tok-type"># -&gt; ALL CHECKS PASSED (31 cases)</span></pre>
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
        <p>Claude Code・Codex・Cursor・Antigravity に配置し、PRD 1 枚から検証を始める。</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">PRACTICAL PLAYBOOKS</span>
        <h3>実践ユースケース 11 選 →</h3>
        <p>複数 PR 合流、公開 API を保つ内部リファクタ、競合トリアージ、TLA+ 連携まで。</p>
      </a>
      <a class="arch-next-card" href="../docs/cli/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>CLI 16 コマンドリファレンス →</h3>
        <p>全コマンド・フラグ・ハンドル連鎖・JSON 出力仕様・終了コードの詳細。</p>
      </a>
    </div>
  </div>
</section>
