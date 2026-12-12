---
layout: archsig.njk
lang: ja
navSection: architecture
docsLayout: true
title: "アーキテクチャ — Unified DSL と SHIGURE エンジン | ArchSig v0.6.0"
heading: "ArchSig アーキテクチャ：Unified DSL と SHIGURE エンジン"
eyebrow: "PRODUCT // ARCHITECTURE"
description: "ArchSig v0.6.0 の内部設計：観測と計算の三層分離、Unified DSL（.atoms / .law / .archmap）の7プリミティブ、Rust 製 SHIGURE エンジン、archsig.lock による SSOT 管理。"
order: 252
llmsLabel: "ArchSig Architecture: DSL & Engine (JA)"
---

ArchSig v0.6.0 は **観測**・**Unified DSL**・**Rust 製 SHIGURE エンジン** の明確な分離の上に成り立っています。

1. **Unified DSL（`.atoms` / `.law` / `.archmap`）**: 厳密数値型（`Z` / `Q` / `Fp`）、代数的データ型、集合・写像、量化子、7つの Law プリミティブ（`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`）により、言語非依存で任意の性質を宣言可能。
2. **SHIGURE エンジン（単体 Rust バイナリ）**: 整合性検証・複数 PR 合成・アリアドネ修復探索・不能原因診断を、監査可能な `evidence` と推測なしの `undetermined` 規律で厳密計算。
3. **SSOT と鮮度管理（`archsig.lock`）**: ソースファイルのハッシュと 1 始まり行範囲を追跡し、静的解析・LLM 読解候補・TLA+ (TLC) 往復をコード実体と同期維持。

*（詳細な構成図・DSL 解説・エンジン計算核の紹介は Issue #7100 のサイトB実装セッションで投入します。）*
