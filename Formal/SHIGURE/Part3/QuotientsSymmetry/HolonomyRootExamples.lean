import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyRootChoice

/-! # Components of the protocol with two isolated vertices

## Implementation notes

No edge can end a nonempty signed path. Thus the reflexive witness and
the failure across the two vertices test the component relation before
and after imposing path laws, without presupposing a root system.
-/

namespace SHIGURE.Holonomy.IsolatedVertices

open CategoryTheory

/-- The graph of Definition 9.10 may have no named edges. -/
local instance : Quiver.{0} Bool where
  Hom _ _ := Empty

/-- Even with no extra path equations in Definition 9.10, quotient paths
retain their endpoints. -/
private def relations : Law Bool := fun {_ _} _ _ => False

/-- The empty signed path at the first vertex is allowed. A path to the
second would need an incoming edge in the symmetrized graph. -/
theorem isolated_component_test :
    (componentSetoid relations).r false false ∧
      ¬ (componentSetoid relations).r false true := by
  refine ⟨⟨𝟙 (vertex relations false)⟩, fun h => ?_⟩
  have eq := (component_eq_iff_nonempty_path relations false true).mpr h
  obtain ⟨w⟩ := (component_eq_iff_signed_path relations false true).mp eq
  cases w with
  | cons _ e => cases e with
    | inl e => exact nomatch e
    | inr e => exact nomatch e

end SHIGURE.Holonomy.IsolatedVertices
