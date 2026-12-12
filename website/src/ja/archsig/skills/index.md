---
layout: archsig.njk
lang: ja
navSection: skills
docsLayout: false
title: "同梱 SKILL 6 本と可視化ガイド — ArchSig v0.6.0"
description: "ArchSig v0.6.0 の同梱 AI エージェント SKILL 6 本の使い分け、導入手順、4 つの HumanGate、そして Layer 1 コード＋Layer 2+ 幾何の単体 HTML 可視化（archsig-visualize）。"
order: 254
llmsLabel: "ArchSig Bundled SKILLs (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">AI-NATIVE // 同梱 SKILL 6 本</span>
      <span class="coord">CODEX · CLAUDE CODE · 汎用エージェント</span>
      <span class="coord">共有規律基盤: SKILLS/_SHARED/</span>
    </div>
    <h1 class="arch-display arch-display-ja">PRD を 1 枚、エージェントに渡す。<br><span class="arch-accent">ルールの検証は SHIGURE に任せる。</span></h1>
    <p class="arch-manifesto-sub">
      ArchSig {{ site.archsigVersion }} には、共通ルール（<code>skills/_shared/</code>）を共有する <strong>6 本の AI エージェント用 SKILL</strong> が同梱されています。
      テストコードの混入防止、<code>static_analysis</code> と <code>llm_candidate</code> の出所分離、<code>archsig.lock</code> によるコード変更の検知を自動化し、重要な 4 つの判断ポイントだけで人間に確認を求めます。
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バンドルをダウンロード ↗</a>
      <a class="btn btn-arch-ghost" href="#visualize-spotlight">archsig-visualize を見る →</a>
      <a class="btn btn-arch-ghost" href="../quickstart/">クイックスタート（15分）</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ROSTER // SEC. 01 — 目的別 SKILL 選択</span>
        <h2>開発のあらゆる局面をカバーする 6 本の専用 SKILL。</h2>
      </div>
      <span class="coord">全 16 コマンド対応 · ソルバ選定不要</span>
    </div>
    <div class="skill-grid">
      <div class="skill-card">
        <span class="coord">ADVISOR // 読み取り専用</span>
        <div class="skill-name">archsig-help</div>
        <p>ファイルを一切変更しない相談役。<em>「ArchSig でできるか？どの SKILL や Law プリミティブを選ぶべきか？」</em>に具体的な手順で答えます。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">version</span>
          <span class="cmd-chip">help</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">DAILY DEV // 仕様・規約監査</span>
        <div class="skill-name">archsig-spec-check</div>
        <p>PRD・仕様書・設計規約・コーディングルールへのコード適合性を検証し、観測不足があれば最小の追加確認箇所を提示します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">init</span>
          <span class="cmd-chip">record</span>
          <span class="cmd-chip">verify</span>
          <span class="cmd-chip">plan-obs</span>
          <span class="cmd-chip">triage</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">PR REVIEW // 既存ワークスペース前提</span>
        <div class="skill-name">archsig-diff-check</div>
        <p>PR やローカル差分のルール違反・鮮度ずれ・複数 PR 合流可否を検査。ワークスペース未構築時は初期 Law 作成を案内して停止します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status --freshness</span>
          <span class="cmd-chip">diff --impact</span>
          <span class="cmd-chip">lock</span>
          <span class="cmd-chip">compose --merge</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">REPAIR &amp; DESIGN // 修復・設計探索</span>
        <div class="skill-name">archsig-design-explore</div>
        <p>最小修復候補の探索、パレート設計比較、不能原因の診断、将来要求への耐性検証、段階移行計画の立案を一貫実行します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">solve --optimize</span>
          <span class="cmd-chip">--diagnose</span>
          <span class="cmd-chip">--future-req</span>
          <span class="cmd-chip">verify --on</span>
        </div>
      </div>

      <div class="skill-card is-featured">
        <span class="coord" style="color:var(--seiji);">SPOTLIGHT // 非破壊 HTML 可視化</span>
        <div class="skill-name">archsig-visualize</div>
        <p>ワークスペースと実コードから、<strong>Layer 2+ 幾何</strong> と <strong>Layer 1 コード構造</strong> が双方向連動する 1 枚の単体対話 HTML を生成します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status</span>
          <span class="cmd-chip">verify</span>
          <span class="cmd-chip">show</span>
          <span class="cmd-chip">explain</span>
          <span class="cmd-chip">単体 HTML</span>
        </div>
      </div>

      <div class="skill-card">
        <span class="coord">INTEGRATED // 全 16 コマンド統合</span>
        <div class="skill-name">archsig-observe</div>
        <p>ゼロからの大規模モデリング、静的解析出力の一括取り込み、複数サービス統合、TLA+（TLC）双方向往復をすべてカバーします。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">全 16 コマンド</span>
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
        <h2 style="color:#f4f7fa;">Layer 2+ アーキテクチャ幾何 ⇄ Layer 1 実コード構造。</h2>
      </div>
      <span class="coord">単体 HTML ファイル · 外部 CDN 依存ゼロ · 非破壊</span>
    </div>
    <div class="viz-spotlight">
      <div>
        <p class="arch-manifesto-sub" style="margin-bottom:16px;">
          <code>archsig-visualize</code> はコードやモデルを一切変更せず、コードと設計の全体像を素早くつかむための 1 枚の自己完結 HTML（<code>$ws/views/&lt;topic-slug&gt;.html</code>）を生成します。インライン CSS / SVG / バニラ JS のみで動作し、必ず 2 つの層を縦方向の双方向リンクで結びます。
        </p>
        <ul style="margin:0 0 18px; padding-left:18px; color:#b4c3d2; font-size:0.93rem; line-height:1.75;">
          <li><strong style="color:#f4f7fa;">Layer 2+ 幾何をクリック／ホバー</strong>すると、それを支える Layer 1 のクラス・関数・依存辺がハイライトされ、Inspector Drawer に実コード抜粋（<code>path:L1-L2</code>）が開きます。</li>
          <li><strong style="color:#f4f7fa;">Layer 1 コードをクリック／ホバー</strong>すると、そのコードが関与する Layer 2+ の境界・階層・Law がハイライトされます。</li>
          <li><strong style="color:#f4f7fa;">正確な追跡性</strong>: 各層 5〜15 ノードに整理し、2〜4 ステップの Guided Tour と折りたたみ式 Law/ArchMap 詳細を内蔵。未観測（<code>missing</code>）領域を緑や「OK」で塗ることは厳禁です。</li>
        </ul>
        <div class="engine-tags">
          <span class="engine-tag">1. 事前偵察（読み取り専用）</span>
          <span class="engine-tag">2. 2〜3 問の視点選定</span>
          <span class="engine-tag">3. 要点の整理</span>
          <span class="engine-tag">4. 単体 HTML 出力</span>
          <span class="engine-tag">5. 注意点と深掘り</span>
        </div>
      </div>
      <div class="blueprint-frame" style="margin-top:0;" role="img" aria-label="Layer 2+ アーキテクチャ幾何・Law と Layer 1 実コード構造・Inspector Drawer の縦方向双方向連動図">
        <svg viewBox="0 0 540 320" fill="none" xmlns="http://www.w3.org/2000/svg" style="min-width:0;">
          <rect x="14" y="14" width="512" height="114" fill="#101b22" stroke="#4fd1c5" stroke-width="1.5"/>
          <rect x="14" y="14" width="512" height="24" fill="#173437"/>
          <text x="26" y="30" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600">LAYER 2+ // アーキテクチャ幾何 &amp; LAW</text>
          <rect x="30" y="52" width="142" height="58" fill="#0b1117" stroke="#304152"/>
          <text x="42" y="75" fill="#f4f7fa" font-family="Noto Sans JP, sans-serif" font-size="12" font-weight="600">階層と地層</text>
          <text x="42" y="94" fill="#8fa3b5" font-family="IBM Plex Mono, monospace" font-size="10">Api · App · Domain</text>
          <rect x="192" y="52" width="152" height="58" fill="#0b1117" stroke="#4fd1c5"/>
          <text x="204" y="75" fill="#5eead4" font-family="Noto Sans JP, sans-serif" font-size="12" font-weight="600">境界の壁と鍵</text>
          <text x="204" y="94" fill="#8fa3b5" font-family="IBM Plex Mono, monospace" font-size="10">invariant required</text>
          <rect x="364" y="52" width="146" height="58" fill="#1d1214" stroke="#f06a57"/>
          <text x="376" y="75" fill="#f06a57" font-family="Noto Sans JP, sans-serif" font-size="12" font-weight="600">違反の亀裂</text>
          <text x="376" y="94" fill="#d9a19a" font-family="IBM Plex Mono, monospace" font-size="10">Domain ↛ Infra</text>

          <line x1="270" y1="132" x2="270" y2="178" stroke="#ecc94b" stroke-width="1.8" stroke-dasharray="4 3"/>
          <polygon points="270,128 264,138 276,138" fill="#ecc94b"/>
          <polygon points="270,182 264,172 276,172" fill="#ecc94b"/>
          <rect x="122" y="144" width="296" height="22" fill="#080c10" stroke="#4a4022"/>
          <text x="270" y="159" text-anchor="middle" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10">ホバー＆クリックによる双方向ハイライト</text>

          <rect x="14" y="186" width="512" height="120" fill="#0e141b" stroke="#304152" stroke-width="1.4"/>
          <rect x="14" y="186" width="512" height="24" fill="#16202a"/>
          <text x="26" y="202" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600">LAYER 1 // 実コード構造 ＋ INSPECTOR DRAWER</text>
          <rect x="30" y="224" width="218" height="66" fill="#080c10" stroke="#25303c"/>
          <text x="42" y="247" fill="#dce6ef" font-family="Noto Sans JP, sans-serif" font-size="12" font-weight="600">クラス・呼出・依存図</text>
          <text x="42" y="266" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="10">OrderSvc → RepoAdapter</text>
          <text x="42" y="281" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="9.5">5〜15 ノードに整理した実構造</text>
          <rect x="264" y="224" width="246" height="66" fill="#080c10" stroke="#4fd1c5"/>
          <text x="276" y="247" fill="#5eead4" font-family="Inter, sans-serif" font-size="12" font-weight="600">Inspector Drawer</text>
          <text x="276" y="266" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10">@ "src/billing.ts:1-4"</text>
          <text x="276" y="281" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="9.5">実コード抜粋 ＋ ArchMap ＋ Law</text>
        </svg>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">SETUP &amp; GOVERNANCE // SEC. 03 — 導入・バイナリ解決・4 つの判断ポイント</span>
        <h2>Codex / Claude Code に配置するだけ。重要な 4 つの判断は人間が握る。</h2>
      </div>
      <span class="coord">POSIX SH スモークテスト（31 ケース）</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">INSTALLATION // 3 段階バイナリ解決</span>
        <h3><code>skills/_shared/</code> と <code>skills/archsig-*/</code> を並列配置</h3>
        <p><code>.codex/skills/</code>・<code>$CODEX_HOME/skills/</code>・<code>.claude/skills/</code> の同じ親ディレクトリへ配置します。各 SKILL は (1) 明示パス / <code>$ARCHSIG_BIN</code> → (2) <code>"$skill/../../bin/archsig"</code> → (3) <code>$PATH</code> の順で自動解決し、<code>archsig version</code> を検証します。</p>
<pre class="qs-code">sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke</pre>
      </div>
      <div class="cap-cell">
        <span class="coord">PROMPTING PATTERN // 4 つの依頼要素</span>
        <h3>対象リポジトリ（<code>--root</code>）と書込み先（<code>$work</code>）を分離</h3>
        <p>(1) 固定リビジョンの対象実装、(2) 守りたい <code>invariant required</code>、(3) 許容変更（<code>fix</code> / <code>allow</code>）、(4) 目的（検証・修復・合流・可視化・段階移行）を明示して依頼します。</p>
<pre class="qs-code">$archsig-observe で repo=/path/to/repo (--root) と work=/tmp/archsig-work を分離初期化。
保存: Domain -&gt; Infra 依存禁止と層別ファンアウト上限。
許容: 依存先差し替え（from は fix）。verify / triage / solve まで実行。</pre>
      </div>
    </div>

    <div class="arch-compare-wrap" style="margin-top:24px;">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>HumanGate コード</th>
            <th><code>action: "ask_human"</code> が返る局面</th>
            <th class="col-archsig">人間が確認・決定すること</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><code>adopt_required_law</code></td>
            <td>実装の慣習や仕様候補が見つかったとき</td>
            <td class="col-archsig">今後も強制する <code>invariant required</code> として採用するか</td>
          </tr>
          <tr>
            <td><code>confirm_observation</code></td>
            <td><code>llm_candidate</code> や複数候補が競合したとき</td>
            <td class="col-archsig">引用されたソース行を確認し、どれを確定事実とするか</td>
          </tr>
          <tr>
            <td><code>review_constraints_or_scope</code></td>
            <td>解なし（<code>refuted</code>）や計算上限に達したとき</td>
            <td class="col-archsig">どの保存ルール・許容変更範囲・上限値を見直すか</td>
          </tr>
          <tr>
            <td><code>choose_among_solutions</code></td>
            <td>複数の有効候補ハンドル（<code>#0, #1, ...</code>）が出たとき</td>
            <td class="col-archsig">どの修復候補・最小変更範囲・追加観測計画を採用するか</td>
          </tr>
        </tbody>
      </table>
    </div>

    <div class="arch-next-grid" style="margin-top:32px;">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 15 MIN</span>
        <h3>クイックスタート（15 分）→</h3>
        <p>バイナリ確認・31 ケーススモークテストから billing 修復一周まで。</p>
      </a>
      <a class="arch-next-card" href="../docs/tla/">
        <span class="coord">CONCURRENCY // TLC</span>
        <h3>TLA+ 双方向連携 →</h3>
        <p><code>archsig-observe</code> による状態遷移の TLA+ 出力と反例取り込み。</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>実践ユースケース集 →</h3>
        <p>6 本の SKILL と全 16 コマンドを組み合わせた具体的な実践手順。</p>
      </a>
    </div>
  </div>
</section>
