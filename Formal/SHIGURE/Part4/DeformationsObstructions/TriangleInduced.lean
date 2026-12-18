import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleReduced

/-! # The quotient presheaf already has the required sections (Example 12.14) -/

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

/-- The factored map on an ambient representative. -/
theorem induced_apply (X : (Opens Point)ᵒᵖ) (f : (sections R).obj X) :
    (induced r).app X (((law r).generated J).reduce.app X f) =
      (push (residue r)).app X f := rfl

/-- This factorization is an isomorphism on every open. -/
theorem bijective (X : (Opens Point)ᵒᵖ) : Function.Bijective ((induced r).app X) := by
  constructor
  · intro a b e
    apply sub_eq_zero.mp
    obtain ⟨f,h⟩ := ((law r).generated J).reduce_onto X (a - b)
    rw [← h,Conormal.Ideals.reduce_zero,← push_zero,← induced_apply,h,map_sub,e,sub_self]
  · intro y
    obtain ⟨f,h⟩ := push_onto (residue r) Ideal.Quotient.mk_surjective X y
    exact ⟨((law r).generated J).reduce.app X f,(induced_apply r X f).trans h⟩

/-- The sectionwise quotients form the locally constant presheaf of the quotient. -/
def rawIso : ((law r).generated J).raw ≅ sections (reduced r) :=
  NatIso.ofComponents
    (fun X => (RingEquiv.ofBijective ((induced r).app X).hom (bijective r X)).toCommRingCatIso)
    (fun i => (induced r).naturality i)

end SHIGURE.Triangle
