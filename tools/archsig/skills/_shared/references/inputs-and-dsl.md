# Unified Inputs and DSL Reference

Layer boundaries, `Origin` provenance rules, the 5 non-confusion rules, and conclusion-injection prohibitions are defined once in [Core Rules](core-rules.md). This reference documents Unified DSL grammar, strict types, contextual keywords, and formatting.

## 1. File Types and Anchoring

- ArchSig v0.6.1 rejects legacy JSON inputs completely and uses UTF-8 (no BOM) Unified DSL files: `archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, plus CLI-managed `archsig.lock`.
- Invisible/bidirectional Unicode characters trigger exit `65`. Only `//` and `///` comments are valid.
- **Case-separated identifiers**: `UpperIdent` (`[A-Z][A-Za-z0-9_]*`) for modules, `entity`, `arrow`, `data`, constructors; `LowerIdent` (`[a-z][A-Za-z0-9_]*`) for fields, variables, declarations, `snapshot`, `subject`, `origin`, `interpretation`, `branch`, `trace`.
- **Contextual field keywords vs reserved `LOWER_KEYWORDS`**: Structural/command words (`version`, `count`, `cost`, `domain`, `origin`, `phase`, `step`, `limit`, `data`, `map`, `view`, `change`, `schema`, `law`, `update`, `note`, `root`, `subject`, `alias`, `candidate`, `operation`, `invariant`, `expose`, `migration`, `correspondence`, `bridge`, etc.) are valid **entity and arrow field names** directly without renaming. However, `owned by <param>` owner parameters, `subject`/`snapshot`/`origin`/`interpretation`/`branch`/`trace` IDs, and `view`/`invariant`/`operation`/`change` declaration parameters must be non-keyword `LowerIdent`s (avoiding `LOWER_KEYWORDS` such as `bridge`, `step`, `phase`, `origin`, `domain`, `data`, `map`, `limit`, `version`, `count`, `cost`). For field names, reserve only expression/value keywords (`true`, `false`, `unit`, `none`, `some`, `missing`, `self`, `and`, `or`, `not`, `implies`, `in`, `mod`, `rem`, `if`, `then`, `else`, `let`, `match`, `fn`, `forall`, `exists`) and `arrow` endpoint names (`from`, `to`).
- **Strict exact types (no floats)**: `Z` (`0`, `-42`; `-0` rejected exit `65`), `Q` (`3/2`, `-5/4`; integer literals coerce to `n/1 : Q`, variable division `/` and `1/0` rejected), `Fp(p)` (`2 mod 7` for prime `p >= 2`), `Unit`, `Bool`, `Text`, `Ref<E>`, `Owned<E, owner>`, tuples `(T0, T1)` (`t.0`), `List<T>`, `Set<T>`, `Option<T>`, `Map<K, V>` (`K` finite: `Bool`, `Fp(p)`, finite `data`, `Ref`, `Owned`, or tuples thereof), `Fn<(Args) -> Ret>`. Implicit mixing between `Z`, `Q`, and `Fp(p)` is rejected.

## 2. Complete Workspace (`archsig.workspace`) and Schema (`*.atoms`) Examples

`archsig init` generates an empty `archsig.workspace` (`schemas []; laws []; maps [];`). Add created paths and optional default snapshot/limits:

```archsig
workspace LayeredAudit {
  root ".";
  schemas ["schemas/layered.atoms"];
  laws ["laws/layered.law"];
  maps ["maps/layered.archmap"];
  default_snapshot v2;
  limit max_enum_points = 512;
}
```

Schema declarations (`*.atoms`) require non-empty description `StringLit`s on every `entity` field, `data` constructor, and `align`:

```archsig
schema Layered version 1 {
  data Layer "architectural tier" {
    Api "HTTP handler tier";
    App "use-case orchestration tier";
    Domain "core domain rules";
    Infra "persistence and I/O";
  }

  entity System "bounded system" {
    version: Z "schema revision";
    max_rank: Map<Layer, Z> "tier ceiling by layer";
  }

  entity Module owned by sys: System "owned module" {
    layer: Layer "assigned architectural layer";
    limit: Z "permitted fan-out";
    notes: Option<Text> "optional note";
  }

  arrow Dependency owned by sys: System "module dependency edge" {
    from: Module;
    to: Module;
  }
}
```

## 3. Complete Unified Law DSL (`*.law`): All 7 Primitives

Use `==` for equality and `=` for binding/definition; `x.f'` denotes post-change state inside `operation`, `change` (`goal`/`invertible`). Leaving `x.f` unprimed in `goal`/`invertible` constrains the pre-change state (if it causes `refuted` on an `allow`-targeted slot, `solve` emits `goal_references_pre_state_of_allowed_slot` with an `x.f'` hint). Chained comparisons (`a < b < c`) are rejected; write explicit `a < b and b < c`.

```archsig
law ArchitectureRules using Layered {
  view layer_rank(l: Layer): Z = match l {
    Layer.Api => 0;
    Layer.App => 1;
    Layer.Domain => 2;
    Layer.Infra => 3;
  };

  expose pub_contract(s: System) {
    reads s.version;
    observe_cost s.max_rank = 1;
  }

  invariant required no_upward_or_domain_to_infra(s: System) {
    forall d in owned<Dependency>(s). let src_r = layer_rank(d.from.layer) in let dst_r = layer_rank(d.to.layer) in src_r <= dst_r and not (d.from.layer == Layer.Domain and d.to.layer == Layer.Infra)
  }

  invariant required mod_within_ceiling(s: System, m: Owned<Module, s>) {
    (exists d in owned<Dependency>(s). d.from == m or d.to == m) and m.limit <= s.max_rank[m.layer]
  }

  operation bump_limit(s: System, m: Owned<Module, s>, delta: Z) when delta > 0 and m.limit + delta <= s.max_rank[m.layer] {
    m.limit' = m.limit + delta;
  }

  operation bump_version(s: System) {
    s.version' = s.version + 1;
  }

  change reclassify_module(s: System, m: Owned<Module, s>, target_layer: Layer) {
    fix m.limit;
    allow m.layer = target_layer cost 1;
    goal m.layer' == Layer.App;
  }

  correspondence tier_equiv(a: System -> b: System) {
    map a.version -> b.version;
    preserve no_upward_or_domain_to_infra;
  }

  migration rollout(s: System) {
    max_concurrent_changes 1;
    max_temporary_bridges 1;
    max_steps 2;
    phase p0;
    phase p1;
    step decouple from p0 to p1 via ArchitectureRules.bump_version changes [s.version] cost 1 width 1;
  }
}
```

> Note: `fix` / `allow` targets must be 1-hop `<param>.<field>` paths on a declared parameter, and `solve` supports finite `data` / `Bool` / `Z` / `Q` / `Fp(p)` field rewrites. Rewriting `Owned<E, owner>` / `Ref<E>` arrow endpoints is outside current polynomial lowering (`undetermined`).

## 4. Observation DSL (`*.archmap`) Example

Anchors use `@ "rel/path:L1-L2"` (`observed` inherits only from `observed`; `proposed` may extend `observed`). Duplicate field assignments inside the same `subject`/`update` block (`duplicate_field_assignment`) and same-snapshot conflicting `llm_candidate` `update` overwrites of `static_analysis`/`human_adopted` values (`cross_origin_overwrite_blocked`) are rejected with exit `65` (use `candidate` + `archsig triage`, or `extends` in a new snapshot):

```archsig
archmap LayeredObs using Layered {
  origin sa_deps observed via static_analysis @ "src/domain.rs:1-4";

  origin llm_hint proposed via llm_candidate @ "src/api.rs:2-5" note "unverified cap";

  snapshot v1 by sa_deps {
    subject sys: System {
      version = 1;
      max_rank = map {Layer.Api => 4, Layer.App => 4, Layer.Domain => 2, Layer.Infra => 4};
    }

    subject m_domain: Module owned by sys {
      layer = Layer.Domain;
      limit = 2;
      notes = none;
    }

    subject m_app: Module owned by sys {
      layer = Layer.App;
      limit = 3;
      notes = some("coordinator");
    }

    subject edge_1: Dependency owned by sys {
      from = @v1/m_app;
      to = @v1/m_domain;
    }

    complete Dependency by sa_deps @ "src/domain.rs:1-4";

    complete Module by sa_deps @ "src/domain.rs:1-4";

    candidate m_domain.limit = 1 by llm_hint;
  }

  snapshot v2 extends v1 by sa_deps {
    update m_domain {
      limit = 2;
    }
  }
}
```

Advanced forms: `complete TypeRef [where Field == subj] by origin [@ "..."];`, `remove complete TypeRef [where Field == subj];`, `candidate alias a == b by o;`, `interpretation id on snap { branch b1(p: Q) where ... by o { ... } }`, `trace id on Entity[,@subj] observing Type by o { [] => ...; [op(1)] => ...; }`.

## 5. Canonical Formatting (`archsig fmt`)

`archsig fmt` enforces 2-space indentation, LF newlines, zero trailing whitespace, reduced fractions, and normalized `Fp(p)` (`0..p-1`). Run `archsig fmt --check` before every lock/verify step and in CI.
