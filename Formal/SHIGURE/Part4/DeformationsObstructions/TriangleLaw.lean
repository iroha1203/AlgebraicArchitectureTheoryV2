import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRead
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerators

/-! # The law with a globally specified constant residual (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}
open Conormal

/-- The generator on every open is the restriction of the same global value. -/
def law (r : R) : Residuals (sections R) where
  values X := {const X.unop r}
  stable {X Y} i x := by
    rintro rfl
    exact cut i.unop r

/-- The prescribed value is the only primitive residual on each open. -/
theorem law_iff (r : R) (x : (sections R).obj (op A)) :
    x ∈ (law r).values (op A) ↔ x = const A r := Iff.rfl

/-- Pull back a residual along an arbitrary inclusion. -/
theorem law_cut (r : R) (i : A ⟶ W) :
    (sections R).map i.op (const W r) ∈ (law r).values (op A) :=
  cut i r

end SHIGURE.Triangle
