---
layout: archsig.njk
lang: ja
navSection: architecture
docsLayout: false
title: "アーキテクチャ — Unified DSL と SHIGURE エンジン | ArchSig v0.6.0"
description: "ArchSig v0.6.0 の内部設計：全体構成ブループリント図、Unified DSL 7 プリミティブと厳密型、Rust 製 SHIGURE エンジン、archsig.lock SSOT と 3 値判定規律。"
order: 252
llmsLabel: "ArchSig Architecture: DSL & Engine (JA)"
---
<section class="arch-manifesto-hero surface-arch-dark">
  <div class="arch-shell">
    <div class="arch-meta-strip">
      <span class="version-badge">ARCHITECTURE // BLUEPRINT</span>
      <span class="coord">UNIFIED DSL ＋ RUST SHIGURE ENGINE</span>
      <span class="coord">外部ランタイム不要 · 言語非依存</span>
    </div>
    <h1 class="arch-display arch-display-ja">単一の Unified DSL。<br><span class="arch-accent">単体の Rust 代数エンジン。</span></h1>
    <p class="arch-manifesto-sub">
      ArchSig v0.6.0 は、<strong>言語固有のコード観測</strong> と <strong>厳密な代数計算</strong> をはっきり分離しています。
      多言語リポジトリから観測した事実を単一の UTF-8 DSL へまとめ、単体 Rust バイナリの中で検証・修復・マージ判定まで一貫して計算します。
    </p>
    <div class="blueprint-frame" role="img" aria-label="ArchSig v0.6.0 全体アーキテクチャ図：ソースコード SSOT と archsig.lock、観測レイヤ（静的解析＋同梱 6 LLM SKILL）、Unified DSL（.atoms / .law / .archmap）、Rust 製 SHIGURE エンジン、監査可能出力（正規 JSON・根拠・TLA+ 往復）">
      <svg viewBox="0 0 1120 310" fill="none" xmlns="http://www.w3.org/2000/svg">
        <defs>
          <marker id="arr-seiji-ja" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#4fd1c5"/>
          </marker>
          <marker id="arr-amber-ja" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#ecc94b"/>
          </marker>
        </defs>
        <rect x="6" y="6" width="1108" height="298" stroke="#25303c" stroke-width="1" stroke-dasharray="4 4"/>
        <!-- Stage 1 -->
        <rect x="24" y="54" width="184" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="24" y="54" width="184" height="26" fill="#151f29"/>
        <text x="36" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">01 // SSOT</text>
        <text x="36" y="106" fill="#f4f7fa" font-family="Noto Sans JP, sans-serif" font-size="14" font-weight="600">実ソースコード</text>
        <text x="36" y="126" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10.5">TS · Rust · Go · Py · SQL</text>
        <line x1="36" y1="142" x2="196" y2="142" stroke="#25303c"/>
        <text x="36" y="162" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="11">archsig.lock</text>
        <text x="36" y="180" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">SHA-256 · byte spans</text>
        <text x="36" y="196" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">@ "path:L1-L2" 鮮度監視</text>
        <line x1="208" y1="135" x2="240" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji-ja)"/>
        <!-- Stage 2 -->
        <rect x="244" y="54" width="194" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="244" y="54" width="194" height="26" fill="#151f29"/>
        <text x="256" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">02 // OBSERVATION</text>
        <text x="256" y="106" fill="#f4f7fa" font-family="Noto Sans JP, sans-serif" font-size="14" font-weight="600">観測レイヤ</text>
        <text x="256" y="130" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="10.5">· 静的解析 / コンパイラ</text>
        <text x="256" y="148" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">· 同梱 6 LLM SKILL 群</text>
        <text x="256" y="166" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="10.5">· 人間確定の仕様規約</text>
        <line x1="256" y1="180" x2="426" y2="180" stroke="#25303c"/>
        <text x="256" y="198" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">来歴を分離して記録</text>
        <line x1="438" y1="135" x2="470" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji-ja)"/>
        <!-- Stage 3 -->
        <rect x="474" y="54" width="184" height="162" fill="#0e141b" stroke="#4fd1c5" stroke-width="1.4"/>
        <rect x="474" y="54" width="184" height="26" fill="#13292c"/>
        <text x="486" y="71" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">03 // UNIFIED DSL</text>
        <text x="486" y="106" fill="#f4f7fa" font-family="Noto Sans JP, sans-serif" font-size="14" font-weight="600">統一 UTF-8 DSL</text>
        <text x="486" y="130" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="11">*.atoms   (スキーマ)</text>
        <text x="486" y="149" fill="#7cc4fa" font-family="IBM Plex Mono, monospace" font-size="11">*.law     (7 プリミティブ)</text>
        <text x="486" y="168" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="11">*.archmap (観測事実)</text>
        <line x1="486" y1="182" x2="646" y2="182" stroke="#25303c"/>
        <text x="486" y="199" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10">厳密型・結論注入禁止</text>
        <line x1="658" y1="135" x2="690" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji-ja)"/>
        <!-- Stage 4 -->
        <rect x="694" y="42" width="194" height="186" fill="#101b22" stroke="#4fd1c5" stroke-width="2"/>
        <rect x="694" y="42" width="194" height="28" fill="#18383a"/>
        <text x="706" y="60" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="10" font-weight="600" letter-spacing="0.08em">04 // RUST CORE</text>
        <text x="706" y="96" fill="#ffffff" font-family="Inter, sans-serif" font-size="15" font-weight="700">SHIGURE エンジン</text>
        <text x="706" y="116" fill="#9eb1c4" font-family="IBM Plex Mono, monospace" font-size="10.5">統一アーキテクチャ IR</text>
        <line x1="706" y1="128" x2="876" y2="128" stroke="#284047"/>
        <text x="706" y="147" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· 強 Kleene 3値 &amp; MUS</text>
        <text x="706" y="164" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Q/Fp RREF · SNF/CRT</text>
        <text x="706" y="181" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· Gröbner · Syzygy · Artin</text>
        <text x="706" y="198" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10">· 木分解 DP · Hankel</text>
        <text x="706" y="216" fill="#4fd1c5" font-family="IBM Plex Mono, monospace" font-size="9.5">Formal/SHIGURE/ に立脚</text>
        <line x1="888" y1="135" x2="920" y2="135" stroke="#4fd1c5" stroke-width="1.6" marker-end="url(#arr-seiji-ja)"/>
        <!-- Stage 5 -->
        <rect x="924" y="54" width="172" height="162" fill="#0e141b" stroke="#304152" stroke-width="1.2"/>
        <rect x="924" y="54" width="172" height="26" fill="#151f29"/>
        <text x="936" y="71" fill="#8395a7" font-family="IBM Plex Mono, monospace" font-size="10" letter-spacing="0.08em">05 // OUTPUT</text>
        <text x="936" y="106" fill="#f4f7fa" font-family="Noto Sans JP, sans-serif" font-size="14" font-weight="600">監査可能な出力</text>
        <text x="936" y="129" fill="#5eead4" font-family="IBM Plex Mono, monospace" font-size="10.5">正規 JSON / -H</text>
        <text x="936" y="147" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10.5">型付きハンドル (h_...)</text>
        <text x="936" y="165" fill="#dce6ef" font-family="IBM Plex Mono, monospace" font-size="10.5">根拠 ＋ 行番号参照</text>
        <line x1="936" y1="179" x2="1084" y2="179" stroke="#25303c"/>
        <text x="936" y="198" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">⇄ TLA+ / TLC 双方向</text>
        <!-- Feedback loop -->
        <path d="M 1010 216 L 1010 264 L 341 264 L 341 220" stroke="#ecc94b" stroke-width="1.3" stroke-dasharray="5 4" marker-end="url(#arr-amber-ja)"/>
        <rect x="500" y="250" width="360" height="26" fill="#080c10" stroke="#3b3520"/>
        <text x="680" y="267" text-anchor="middle" fill="#ecc94b" font-family="IBM Plex Mono, monospace" font-size="10.5">plan-obs · next_actions · tla ingest（フィードバックループ）</text>
      </svg>
      <div class="blueprint-caption">
        <span>FIG. 01 — 三層分離アーキテクチャとフィードバックループ</span>
        <span>結論注入禁止 · 来歴保持 · 決定論的正規 JSON</span>
      </div>
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">UNIFIED DSL // SEC. 01 — 厳密型と 7 つのプリミティブ</span>
        <h2>あらゆる設計ルールを、1 つの文法で書き切る。</h2>
      </div>
      <span class="coord">浮動小数点なし · ARCHSIG FMT 正規化</span>
    </div>
    <p style="max-width:74ch; color:var(--sumi-soft); margin:0 0 12px;">
      スキーマ（<code>*.atoms</code>）・設計ルール（<code>*.law</code>）・観測マップ（<code>*.archmap</code>）を単一の厳密型 DSL に統一。丸め誤差や暗黙の型混在、結論の決め打ち入力を文法レベルで防ぎます。
    </p>
    <div class="type-ribbon" aria-label="Unified DSL の厳密型">
      <span class="type-pill"><strong>Z</strong> 厳密整数</span>
      <span class="type-pill"><strong>Q</strong> 厳密有理数 (3/2)</span>
      <span class="type-pill"><strong>Fp(p)</strong> 素数有限体</span>
      <span class="type-pill"><strong>data</strong> 代数的データ型</span>
      <span class="type-pill"><strong>Set&lt;T&gt; · Map&lt;K,V&gt; · List&lt;T&gt;</strong></span>
      <span class="type-pill"><strong>Ref&lt;E&gt; · Owned&lt;E, owner&gt;</strong></span>
      <span class="type-pill"><strong>arrow</strong> 有向関係</span>
      <span class="type-pill"><strong>forall / exists</strong> 量化子</span>
    </div>

    <div class="primitive-grid">
      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">01 // view</span>
          <span class="coord">導出ヘルパー</span>
        </div>
        <p class="primitive-desc">すべての Law から再利用できる純粋関数とパターンマッチ。</p>
<pre class="primitive-code"><span class="tok-kw">view</span> layer_rank(l: <span class="tok-type">Layer</span>): <span class="tok-type">Z</span> = <span class="tok-kw">match</span> l {
  Layer.Api =&gt; 0; Layer.App =&gt; 1;
  Layer.Domain =&gt; 2; Layer.Infra =&gt; 3;
};</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">02 // expose</span>
          <span class="coord">公開 API 境界</span>
        </div>
        <p class="primitive-desc">公開インターフェースと観測コストを宣言（<code>verify</code> / <code>plan-obs</code> 用）。</p>
<pre class="primitive-code"><span class="tok-kw">expose</span> public_api(b: <span class="tok-type">BillingService</span>) {
  read b.total_due <span class="tok-kw">cost</span> 1;
  read b.currency  <span class="tok-kw">cost</span> 1;
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">03 // invariant</span>
          <span class="coord">必須・推奨ルール</span>
        </div>
        <p class="primitive-desc">業務保存則や層間依存禁止などの不変条件を厳密算術で記述。</p>
<pre class="primitive-code"><span class="tok-kw">invariant required</span> no_domain_to_infra(s: <span class="tok-type">System</span>) {
  <span class="tok-kw">forall</span> d <span class="tok-kw">in</span> owned&lt;Dependency&gt;(s).
    layer_rank(d.from.layer) &lt;= layer_rank(d.to.layer)
    <span class="tok-kw">and not</span> (d.from.layer == Layer.Domain <span class="tok-kw">and</span> d.to.layer == Layer.Infra)
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">04 // operation</span>
          <span class="coord">状態遷移</span>
        </div>
        <p class="primitive-desc">ガード付き状態遷移を記述。単体検証に加え TLA+ / TLC へ自動出力。</p>
<pre class="primitive-code"><span class="tok-kw">operation</span> ship_order(o: <span class="tok-type">Order</span>)
  <span class="tok-kw">when</span> o.status == Status.Paid <span class="tok-kw">and</span> o.stock &gt;= o.qty {
  o.status' = Status.Shipped;
  o.stock'  = o.stock - o.qty;
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">05 // change</span>
          <span class="coord">許容修復範囲</span>
        </div>
        <p class="primitive-desc">固定箇所（<code>fix</code>）と変更可能範囲・コスト（<code>allow</code>）を宣言し <code>solve</code> に修復案を計算させる。</p>
<pre class="primitive-code"><span class="tok-kw">change</span> reroute(s: <span class="tok-type">System</span>, d: Owned&lt;Dependency, s&gt;, target: Owned&lt;Module, s&gt;) {
  <span class="tok-kw">fix</span> d.from;
  <span class="tok-kw">allow</span> d.to = target <span class="tok-kw">cost</span> 1;
  <span class="tok-kw">goal</span> <span class="tok-kw">not</span> (d.from.layer == Layer.Domain <span class="tok-kw">and</span> d.to'.layer == Layer.Infra);
}</pre>
      </div>

      <div class="primitive-card">
        <div class="primitive-head">
          <span class="primitive-kw">06 // correspondence</span>
          <span class="coord">安全な内部置換</span>
        </div>
        <p class="primitive-desc">新旧データ構造やサービス間の対応を宣言し、振る舞い保存置換を検証。</p>
<pre class="primitive-code"><span class="tok-kw">correspondence</span> legacy_to_v2(old: <span class="tok-type">LegacyStore</span>, new: <span class="tok-type">BucketStore</span>) {
  <span class="tok-kw">preserve</span> old.total_progress == sum_buckets(new.buckets);
}</pre>
      </div>

      <div class="primitive-card is-wide">
        <div class="primitive-head">
          <span class="primitive-kw">07 // migration</span>
          <span class="coord">段階移行計画</span>
        </div>
        <p class="primitive-desc">すべての中間デプロイ状態で必須 Law が保たれるかを段階ごとに検証。</p>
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
        <span class="coord">SHIGURE ENGINE // SEC. 02 — ソルバ自動選択</span>
        <h2 style="color:#f4f7fa;">ソルバを選ぶ必要はない。単体 Rust バイナリが自動で最適手法を選ぶ。</h2>
      </div>
      <a class="btn btn-arch-ghost" href="../../aat/">Lean 形式化済み理論を見る ↗</a>
    </div>
    <p class="arch-manifesto-sub" style="margin-bottom:8px;">
      ArchSig は DSL を自動コンパイルし、Lean で検証された <strong>AAT / SHIGURE</strong> に基づく最適な厳密計算バックエンドへディスパッチします。
    </p>
    <div class="engine-grid">
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 01 // 部分観測論理</span>
        <h3>強 Kleene 3 値評価 &amp; MUS トリアージ</h3>
        <p>未観測ファイルが残っていても正確に評価し、静的解析と LLM 読解の食い違いを最小競合集合（MUS）で優先順位付けします。</p>
        <div class="engine-tags">
          <span class="engine-tag">強 Kleene 3 値論理</span>
          <span class="engine-tag">MUS 最小競合抽出</span>
          <span class="engine-tag">verify / triage</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 02 // 線形・整数代数</span>
        <h3>Q / Fp RREF・整数 SNF / CRT・Hodge</h3>
        <p>丸め誤差ゼロで有理数・有限体方程式を解き、整数制約ゆえの不能原因を特定し、修復コストの下界も算出します。</p>
        <div class="engine-tags">
          <span class="engine-tag">Q / Fp RREF</span>
          <span class="engine-tag">整数 SNF &amp; CRT</span>
          <span class="engine-tag">離散 Hodge</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 03 // 代数幾何コア</span>
        <h3>Gröbner・Syzygy・Artin・Chevalley</h3>
        <p>非線形多項式制約、厳密反証、商空間、安全状態集合をアーキテクチャ上で直接計算します。</p>
        <div class="engine-tags">
          <span class="engine-tag">Gröbner &amp; Rabinowitsch</span>
          <span class="engine-tag">Syzygy &amp; Artin</span>
          <span class="engine-tag">Chevalley 像</span>
        </div>
      </div>
      <div class="engine-card">
        <span class="coord" style="color:var(--seiji-bright);">BACKEND 04 // グラフ・系列・並行性</span>
        <h3>木分解 DP・Hankel・TLA+ 連携</h3>
        <p>依存グラフを木分解 DP で高速処理し、入出力トレースから線形モデルを復元、並行遷移は TLC と往復検証します。</p>
        <div class="engine-tags">
          <span class="engine-tag">自動木分解 DP</span>
          <span class="engine-tag">Hankel 最小実現</span>
          <span class="engine-tag">TLA+ / TLC 往復</span>
        </div>
      </div>
    </div>

    <div class="arch-dark-code" style="margin-top:24px;">
<span class="tok-muted">// 全 16 コマンド — 既定は正規 JSON、-H で人間向け要約を表示</span>
<span class="tok-kw">準備・SSOT 管理 (5)</span>   init · fmt · lock · record · status
<span class="tok-kw">計算・検証 (6)</span>        verify · solve · compose · triage · plan-obs · diff
<span class="tok-kw">照会・外部連携 (3)</span>    show · explain · tla (export / ingest)
<span class="tok-kw">情報表示 (2)</span>          version · help
    </div>
  </div>
</section>

<section class="arch-light-band surface-arch-light">
  <div class="arch-shell">
    <div class="arch-section-head">
      <div>
        <span class="coord">SSOT &amp; DISCIPLINE // SEC. 03 — モデル乖離も推測も許さない</span>
        <h2>実ソースコードが常に正（SSOT）。</h2>
      </div>
      <span class="coord">鮮度監視 ＋ 3 値判定規律</span>
    </div>
    <div class="cap-grid">
      <div class="cap-cell">
        <span class="coord">SSOT LOCKING // ARCHSIG.LOCK</span>
        <h3>行番号だけ書き、ハッシュは CLI が自動管理</h3>
        <p><code>@ "src/billing.ts:1-4"</code> と書くだけ。<code>archsig lock</code> が SHA-256 を自動管理し、行ずれは <code>lock --relocate</code> で追従、中身が変わった箇所だけ影響範囲を特定します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">status --freshness</span>
          <span class="cmd-chip">lock --relocate</span>
          <span class="cmd-chip">diff --impact</span>
        </div>
      </div>
      <div class="cap-cell">
        <span class="coord">VERDICT DISCIPLINE // EXIT 0 · 1 · 2</span>
        <h3>厳格な 3 値判定規律</h3>
        <p><code>established</code>（0）は成立を確定。<code>refuted</code>（1）は行番号つきで違反を特定。<code>undetermined</code>（2）はデータ不足時に推測せず、<code>plan-obs</code> で次の確認箇所を示します。</p>
        <div class="cmd-chips">
          <span class="cmd-chip">established · 0</span>
          <span class="cmd-chip">refuted · 1</span>
          <span class="cmd-chip">undetermined · 2</span>
        </div>
      </div>
    </div>

    <div class="arch-next-grid" style="margin-top:32px;">
      <a class="arch-next-card" href="../quickstart/">
        <span class="coord">HANDS-ON // 5 MIN</span>
        <h3>5 分クイックスタート →</h3>
        <p>バイナリ導入から請求バグ検出・修復計算・再検証までを 5 分で体験。</p>
      </a>
      <a class="arch-next-card" href="../skills/">
        <span class="coord">AI WORKFLOW // 6 SKILLS</span>
        <h3>同梱 SKILL 6 本と可視化 →</h3>
        <p>Claude Code・Codex・Cursor から駆動し、対話 HTML 図を生成する。</p>
      </a>
      <a class="arch-next-card" href="../docs/dsl/">
        <span class="coord">MANUAL // REFERENCE</span>
        <h3>Unified DSL &amp; CLI リファレンス →</h3>
        <p>厳密文法・全フラグ・JSON 出力仕様・終了コードの詳細。</p>
      </a>
    </div>
  </div>
</section>
