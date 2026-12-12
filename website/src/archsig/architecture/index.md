---
layout: archsig.njk
lang: en
navSection: architecture
docsLayout: true
title: "Architecture — Unified DSL & SHIGURE Engine | ArchSig v0.6.0"
heading: "ArchSig Architecture: Unified DSL & SHIGURE Engine"
eyebrow: "PRODUCT // ARCHITECTURE"
description: "Inside ArchSig v0.6.0: the three-layer architecture separating observation from computation, the Unified DSL (.atoms / .law / .archmap), the Rust SHIGURE engine, and archsig.lock SSOT."
order: 202
llmsLabel: "ArchSig Architecture: DSL & Engine (EN)"
---

ArchSig v0.6.0 is built around a clean architectural separation between **Observation**, **Unified DSL**, and the **Rust SHIGURE Engine**:

1. **Unified DSL (`.atoms`, `.law`, `.archmap`)**: Express exact numeric types (`Z`, `Q`, `Fp`), algebraic data types, sets/maps, quantifiers, and 7 Law primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) independently of any programming language.
2. **SHIGURE Engine (Rust single binary)**: Executes exact consistency verification, multi-PR composition, Ariadne repair search, and obstruction diagnosis with auditable `evidence` and strict `undetermined` discipline.
3. **SSOT & Freshness (`archsig.lock`)**: Tracks file hashes and 1-based source line ranges so models stay synchronized with code—bridging static analysis, LLM reading (`llm_candidate`), and TLA+ (TLC) round-trips.

*(Full architectural diagrams, DSL showcase, and engine deep-dive are populated in the Site B session tracked under Issue #7100.)*
