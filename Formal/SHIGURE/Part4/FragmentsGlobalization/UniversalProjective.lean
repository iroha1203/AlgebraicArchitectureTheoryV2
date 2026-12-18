import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-! # Comparing the projective models before scalar extension

## Implementation notes

A derived isomorphism alone need not survive under an additive functor
on complexes. Lifting both directions between K-projective objects
allows us to apply extension of scalars to a homotopy equivalence.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory
universe w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- For two K-projective representatives a derived isomorphism lifts
to the homotopy category. This allows additive scalar extension. -/
def projectiveIso {X Y : CochainComplex C ℤ} [X.IsKProjective] [Y.IsKProjective]
    (e : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj Y) :
    (HomotopyCategory.quotient _ _).obj X ≅ (HomotopyCategory.quotient _ _).obj Y := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let i : Qh.obj (q.obj X) ≅ Qh.obj (q.obj Y) :=
    (quotientCompQhIso C).app X ≪≫ e ≪≫ (quotientCompQhIso C).symm.app Y
  let a := Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective X (q.obj Y))
  let b := Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective Y (q.obj X))
  have ha : Qh.map (a.symm i.hom) = i.hom := a.apply_symm_apply _
  have hb : Qh.map (b.symm i.inv) = i.inv := b.apply_symm_apply _
  refine ⟨a.symm i.hom,b.symm i.inv,?_,?_⟩
  · apply (CochainComplex.IsKProjective.Qh_map_bijective X _).injective
    rw [Functor.map_comp,Qh.map_id,ha,hb,i.hom_inv_id]
  · apply (CochainComplex.IsKProjective.Qh_map_bijective Y _).injective
    rw [Functor.map_comp,Qh.map_id,hb,ha,i.inv_hom_id]

end SHIGURE.Universal
