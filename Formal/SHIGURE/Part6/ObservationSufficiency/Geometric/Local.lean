import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Generic
import Mathlib.AlgebraicGeometry.Cover.Open

/-! # No Zariski-local section in Example 20.11

## Implementation notes

A lift through any nonempty open immersion would compose with the
generic point to yield a rational root. The fiber and pullback-section
equivalence of Part V converts this into an obstruction to sections
of restricted maps. The argument applies to every open cover, including
covers with empty members.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SHIGURE.Diagnostic.Numbering
universe u v
variable (k : Type u) [Field k] {X : Scheme.{u}} (j : X ⟶ torus k)
  [IsOpenImmersion j] (x : X)

include x

/-- The generic point of the torus factors through any nonempty open immersion. -/
theorem generic_factors :
    ∃ i : Spec (.of (RatFunc k)) ⟶ X, i ≫ j = generic k :=
  ⟨IsOpenImmersion.lift j (generic k) (generic_range k j x), IsOpenImmersion.lift_fac _ _ _⟩

/-- There is no regular lift of the inclusion of a nonempty open. -/
theorem no_open_lift : IsEmpty (Fiber j (square k)) := by
  obtain ⟨i,hi⟩ := generic_factors k j x
  refine ⟨fun s => (generic_empty k).false ⟨i ≫ s.val, ?_⟩⟩
  rw [Category.assoc, s.property, hi]

/-- The base-changed squaring morphism has no regular section over any
nonempty open immersion. -/
theorem no_open_section : IsEmpty (Section (pullback.fst j (square k))) :=
  ⟨fun s => (no_open_lift k j x).false ((fiberEquiv j _).symm s)⟩

omit x

/-- In particular this applies to every nonempty Zariski open subset,
with no affineness or principal-open assumption. -/
theorem no_local (U : (torus k).Opens) (hU : (U : Set (torus k)).Nonempty) :
    IsEmpty (Section (pullback.fst U.ι (square k))) := by
  obtain ⟨x,hx⟩ := hU
  exact no_open_section k U.ι ⟨x,hx⟩

/-- No Zariski open cover can carry a regular choice on each member. -/
theorem no_zariski_cover (𝒰 : Scheme.OpenCover.{v} (torus k)) :
    ¬∀ i, Nonempty (Section (pullback.fst (𝒰.f i) (square k))) := by
  obtain ⟨i,x,_⟩ := 𝒰.exists_eq (generic k (IsLocalRing.closedPoint (RatFunc k)))
  exact fun h => (h i).elim (no_open_section k _ x).false

end SHIGURE.Query.Geometric
