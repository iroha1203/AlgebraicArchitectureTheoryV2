import Formal.SHIGURE.Part1.StructureCategory

/-! # Full substructure embeddings (Definition 18.13)

## Implementation notes

The Part 1 structure map already includes the restrictions of total
operations, quantities, partial values and the forward predicate maps.
Use actual equality of the designated carriers and transport along that
equality on fixed sorts. Other inclusions are represented by injections,
so membership in a smaller carrier is membership in the image.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}}

/-- Definition 18.13, with the designated fixed sorts specified in advance. -/
structure FullEmbedding (fixed : Set σ.SortType) (A B : Structure σ) where
  /-- Underlying structural map, including preservation of operation values. -/
  hom : StructureMap A B
  /-- Each carrier embeds. -/
  injective : ∀ s, Function.Injective (hom.onSort s)
  /-- Fixed value sorts have the same carrier. -/
  same : ∀ s ∈ fixed, A.carrier s = B.carrier s
  /-- The embedding is the identity on those carriers. -/
  fixes : ∀ s (h : s ∈ fixed) x, hom.onSort s x = cast (same s h) x
  /-- Primitive relations pull back. -/
  relations : hom.ReflectsRelations
  /-- Primitive partial domains pull back. -/
  domains : hom.ReflectsDomains

namespace FullEmbedding
variable {fixed : Set σ.SortType} {A B : Structure σ} (e : FullEmbedding fixed A B)

/-- The relation pullback in Definition 18.13. -/
theorem relation_iff (r xs) :
    xs ∈ A.relation r ↔ xs.map e.hom.onSort ∈ B.relation r :=
  ⟨e.hom.relation_mem r xs, e.relations r xs⟩

/-- The partial-domain pullback in Definition 18.13. -/
theorem domain_iff (p xs) :
    xs ∈ A.partialDomain p ↔ xs.map e.hom.onSort ∈ B.partialDomain p :=
  ⟨e.hom.partial_mem p xs, e.domains p xs⟩

/-- Defined operation values on known inputs are known, also for partial symbols. -/
theorem graph_lift (op : Operation σ) (xs : Assignment A.carrier op.arity.inputs)
    (y : B.carrier op.arity.output) (hy : B.Graph op (xs.map e.hom.onSort) y) :
    ∃ x, A.Graph op xs x ∧ e.hom.onSort _ x = y := by
  have hex : ∃ x, A.Graph op xs x := by
    cases op with
    | total f => exact ⟨_, (A.graph_total_iff f xs _).mpr rfl⟩
    | quantity q => exact ⟨_, (A.graph_quantity_iff q xs _).mpr rfl⟩
    | partialOp p =>
      have hd := e.domains p xs ((B.graph_partial_iff p _ _).mp hy).1
      exact ⟨_, (A.graph_partial_iff p xs _).mpr ⟨hd, rfl⟩⟩
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, B.graph_rightUnique op (e.hom.map_graph op xs x hx) hy⟩

/-- The graph on known inputs and outputs is exactly the original graph. -/
theorem graph_iff (op : Operation σ) (xs : Assignment A.carrier op.arity.inputs) (x) :
    A.Graph op xs x ↔ B.Graph op (xs.map e.hom.onSort) (e.hom.onSort _ x) := by
  refine ⟨e.hom.map_graph op xs x, fun h => ?_⟩
  obtain ⟨z, hz, he⟩ := e.graph_lift op xs _ h
  exact e.injective _ he ▸ hz

/-- Reflection of the four atoms in the positive language of Part 1. -/
theorem atom_iff {Γ} (a : Atomic σ Γ) (γ : Assignment A.carrier Γ) :
    a.Holds A γ ↔ a.Holds B (γ.map e.hom.onSort) := by
  refine ⟨e.hom.atomic_holds_map a γ, ?_⟩
  cases a with
  | eq i j => exact fun h => e.injective _ h
  | rel r ρ => exact e.relations r (γ.pull ρ)
  | domain p ρ => exact e.domains p (γ.pull ρ)
  | graph op ρ i => exact (e.graph_iff op (γ.pull ρ) (γ i)).mpr

end FullEmbedding
end SHIGURE.Observation
