---
layout: archsig.njk
lang: ja
navSection: skills
docsLayout: false
title: "同梱 SKILL 6 本と可視化ガイド — ArchSig v0.6.0"
description: "ArchSig v0.6.0 の同梱 AI エージェント SKILL 6 本を Claude Code・Codex・Cursor・Antigravity へ 30 秒で導入し、プロンプト 1 本で仕様検証・PR レビュー・修復計算・HTML 可視化を実行する手順。"
order: 254
llmsLabel: "ArchSig Bundled SKILLs (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">AI-NATIVE // 同梱 SKILL 6 本</span>
      <span class="coord">CLAUDE CODE · CODEX · CURSOR · ANTIGRAVITY</span>
      <span class="coord">30 秒でセットアップ完了</span>
    </div>
    <h1 class="arch-display arch-display-ja">PRD を 1 枚、エージェントに渡す。<br><span class="arch-accent">ルールの検証は SHIGURE に任せる。</span></h1>
    <p class="arch-manifesto-sub">
      同梱の <code>skills/</code> フォルダを AI コーディングエージェントへ配置し、目的に合う SKILL を選んで普通の日本語で指示するだけ。
      コード読解はエージェントが、厳密な判定・修復候補の計算・HTML 可視化は <strong>Rust 製 SHIGURE エンジン</strong>が担い、<strong>人間の確認なしに実コードを書き換えることはありません</strong>。
    </p>
    <div class="pane-actions">
      <a class="btn btn-arch-primary" href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バンドルをダウンロード ↗</a>
      <a class="btn btn-arch-ghost" href="#skill-matrix">SKILL を選ぶ →</a>
      <a class="btn btn-arch-ghost" href="#visualize-spotlight">archsig-visualize を見る</a>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">SETUP // SEC. 01 — 30 秒で使い始める</span>
        <h2><code>skills/</code> を配置して、最初のプロンプトを打つだけ。</h2>
      </div>
      <span class="coord">DSL の手書きは不要</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">STEP 01 // SKILL を配置</span>
        <h3><code>skills/_shared/</code> と <code>skills/archsig-*/</code> をコピー</h3>
        <p><a href="{{ site.archsigReleaseUrl }}" target="_blank" rel="noopener noreferrer">{{ site.archsigVersion }} バンドル</a>を展開し、両ディレクトリをエージェントの skills フォルダ（<code>.claude/skills/</code>・<code>.codex/skills/</code>・Cursor・Antigravity）へコピーします。<code>bin/archsig</code> には <code>PATH</code> を通しておきます。</p>
<pre class="qs-code">cp -r /path/to/bundle/skills/_shared /path/to/bundle/skills/archsig-* .claude/skills/</pre>
      </div>
      <div class="cap-cell">
        <span class="coord">STEP 02 // プロンプトを打つ</span>
        <h3>リポジトリと目的をそのまま伝える</h3>
        <p>まずは手元の PRD や設計規約に対して <code>$archsig-spec-check</code> を実行します。テストコードの混入は自動で除外され、仕様の曖昧さや複数案の選択が必要な場面では必ず人間に確認を求めます。</p>
<pre class="qs-code">$archsig-spec-check でこのリポジトリを docs/prd.md と照合して。
違反があれば該当ファイルと行番号を教えて。</pre>
      </div>
    </div>
  </div>
</section>

<section id="skill-matrix" class="arch-light-band surface-arch-light" style="padding-top:0;">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">ROSTER // SEC. 02 — 目的別 SKILL 早見表</span>
        <h2>やりたいことから、6 本の SKILL を選ぶ。</h2>
      </div>
      <span class="coord">目的 → SKILL → プロンプト例 → 得られる結果</span>
    </div>

    <div class="arch-compare-wrap" style="margin-bottom:28px;">
      <table class="arch-compare-table">
        <thead>
          <tr>
            <th>やりたいこと</th>
            <th>SKILL</th>
            <th>そのまま打てるプロンプト例</th>
            <th class="col-archsig">得られる結果</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td><strong>何から始めるか相談したい</strong></td>
            <td><code>archsig-help</code></td>
            <td><code>$archsig-help 層間依存ルールを ArchSig で検査できる？</code></td>
            <td class="col-archsig">最適な SKILL と手順の提案（読み取り専用・ファイル無変更）</td>
          </tr>
          <tr>
            <td><strong>PRD や仕様書とコードを照合</strong></td>
            <td><code>archsig-spec-check</code></td>
            <td><code>$archsig-spec-check src/ が docs/billing-prd.md を満たすか検証して</code></td>
            <td class="col-archsig">行番号つきの違反一覧と、次に確認すべき最小ファイル群</td>
          </tr>
          <tr>
            <td><strong>PR マージ前の影響チェック</strong></td>
            <td><code>archsig-diff-check</code></td>
            <td><code>$archsig-diff-check このブランチの規約違反とマージ競合を調べて</code></td>
            <td class="col-archsig">影響差分・鮮度チェック・複数 PR の合流可否</td>
          </tr>
          <tr>
            <td><strong>最小修復案や設計案を比較</strong></td>
            <td><code>archsig-design-explore</code></td>
            <td><code>$archsig-design-explore 失敗している請求ルールの最小修復案を探して</code></td>
            <td class="col-archsig">優先度つき修復候補・不能原因の診断・段階移行計画</td>
          </tr>
          <tr>
            <td><strong>設計とコードを可視化したい</strong></td>
            <td><code>archsig-visualize</code></td>
            <td><code>$archsig-visualize 層構造と実コードを結ぶ HTML 図を作って</code></td>
            <td class="col-archsig">外部 CDN 不要の単体インタラクティブ HTML 図</td>
          </tr>
          <tr>
            <td><strong>本格モデリング・TLA+ 連携</strong></td>
            <td><code>archsig-observe</code></td>
            <td><code>$archsig-observe 注文の状態遷移をモデル化して TLA+ へ出力して</code></td>
            <td class="col-archsig">全 16 コマンド・静的解析一括取込・TLC 往復検証</td>
          </tr>
        </tbody>
      </table>
    </div>

    <p style="max-width:74ch; color:var(--sumi-soft); font-size:0.92rem; margin:0;">
      <strong>安全設計（人間確認ファースト）：</strong>ArchSig が人間の承認なしに実ソースコードを編集したり、新しい必須ルールを勝手に採用したりすることはありません。観測の食い違い、制約の不能、複数修復案の選択が生じる場面では自動で停止して判断を求めます。
    </p>
  </div>
</section>

<section id="visualize-spotlight" class="arch-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-section-head" style="border-bottom-color:var(--kurotetsu-rule);">
      <div>
        <span class="coord">SPOTLIGHT // SEC. 03 — ARCHSIG-VISUALIZE</span>
        <h2 style="color:#f4f7fa;">Layer 2+ アーキテクチャ幾何 ⇄ Layer 1 実コード構造。</h2>
      </div>
      <span class="coord">単体 HTML ファイル · 外部 CDN 依存ゼロ · 読み取り専用</span>
    </div>
    <div class="viz-spotlight">
      <div>
        <p class="arch-manifesto-sub" style="margin-bottom:16px;">
          <code>archsig-visualize</code> はコードやモデルを一切変更せず、インライン SVG とバニラ JS だけで動く 1 枚の HTML 図（<code>views/&lt;topic&gt;.html</code>）を生成し、設計ルールと実コードを双方向に結びます。
        </p>
        <ul style="margin:0 0 18px; padding-left:18px; color:#b4c3d2; font-size:0.93rem; line-height:1.75;">
          <li><strong style="color:#f4f7fa;">Layer 2+ 幾何をクリック</strong>すると、対応する Layer 1 のクラス・依存辺がハイライトされ、Inspector Drawer に実コード抜粋（<code>path:L1-L2</code>）が開きます。</li>
          <li><strong style="color:#f4f7fa;">Layer 1 コードをクリック</strong>すると、そのコードが関わるすべての境界・階層・Law が即座に浮かび上がります。</li>
          <li><strong style="color:#f4f7fa;">推測ゼロの見通し</strong>：各層 5〜15 ノードに整理し、2〜4 ステップの Guided Tour を内蔵。未観測領域を緑や「OK」で塗ることはありません。</li>
        </ul>
        <div class="engine-tags">
          <span class="engine-tag">非破壊・読み取り専用</span>
          <span class="engine-tag">Guided Tour 内蔵</span>
          <span class="engine-tag">外部 CDN 依存ゼロ</span>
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
    <div class="arch-next-grid">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 5 MIN</span>
        <h3>5 分クイックスタート →</h3>
        <p>バイナリ導入から請求バグ検出・修復計算・再検証までを 5 分で体験。</p>
      </a>
      <a class="arch-next-card" href="../docs/use-cases/">
        <span class="coord">MANUAL // PLAYBOOKS</span>
        <h3>実践ユースケース集 →</h3>
        <p>仕様監査・複数 PR 合流・段階移行の具体的なワークフロー集。</p>
      </a>
      <a class="arch-next-card" href="../docs/tla/">
        <span class="coord">CONCURRENCY // TLC</span>
        <h3>TLA+ 双方向連携 →</h3>
        <p><code>archsig-observe</code> による状態遷移の TLA+ 出力と反例取り込み。</p>
      </a>
    </div>
  </div>
</section>
