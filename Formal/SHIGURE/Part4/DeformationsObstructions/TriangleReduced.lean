import Formal.SHIGURE.Part4.DeformationsObstructions.TrianglePostMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleGenerated
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalFactor

/-! # Reduction by one constant residual (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}
open Conormal
open scoped Ideal.Quotient
variable (r : R)

/-- The ordinary quotient of the ring of values. -/
abbrev reduced := R ⧸ Ideal.span ({r} : Set R)

/-- We take locally constant functions into this discrete quotient. -/
scoped instance reducedTopology : TopologicalSpace (reduced r) := ⊥

/-- The quotient has all its singletons open. -/
scoped instance discreteReduced : DiscreteTopology (reduced r) := ⟨rfl⟩

/-- The coefficient map to the ordinary quotient. -/
abbrev residue : R →+* reduced r := Ideal.Quotient.mk _

/-- Its sectionwise kernel is the generated ideal, without sheafification assumptions. -/
theorem push_zero (X : (Opens Point)ᵒᵖ) (f : (sections R).obj X) :
    (push (residue r)).app X f = 0 ↔ f ∈ ((law r).generated J).atObj X := by
  rw [generated_iff r (A := X.unop)]
  constructor
  · intro e x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg (eval x) e
  · intro h
    exact ext fun x => Ideal.Quotient.eq_zero_iff_mem.mpr (h x)

/-- Factor the pointwise map through the presheaf quotient. -/
def induced : ((law r).generated J).raw ⟶ sections (reduced r) :=
  ((law r).generated J).factor (push (residue r)) fun X f => (push_zero r X f).mpr

end SHIGURE.Triangle
