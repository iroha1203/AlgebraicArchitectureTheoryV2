import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleInduced

/-! # The actual sheaf quotient for the open site of Example 12.14

## Implementation notes

Surjectivity on sections does not follow from the epimorphism of
sheaves alone. For a constant residual we can lift each discrete
value once and postcompose with this choice. This proves that the
raw quotient already gives the sheaf on every open and identifies
its quotient map with the one used in Theorem 12.13.
-/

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

/-- In this case the presheaf quotient satisfies descent. -/
theorem raw_sheaf : Presheaf.IsSheaf J ((law r).generated J).raw :=
  (Presheaf.isSheaf_of_iso_iff (rawIso r)).mpr
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mpr (sheaf _))

/-- The natural identification after sheafification. -/
def quotientIso : ((law r).generated J).quotient J ≅ sections (reduced r) := by
  letI := isIso_toSheafify J (raw_sheaf r)
  exact (asIso (toSheafify J ((law r).generated J).raw)).symm ≪≫ rawIso r

/-- The isomorphism sends the actual quotient map to pointwise reduction. -/
theorem quotient_map :
    ((law r).generated J).project J ≫ (quotientIso r).hom = push (residue r) := by
  letI := isIso_toSheafify J (raw_sheaf r)
  rw [Ideals.project,quotientIso,Iso.trans_hom,Category.assoc,Iso.symm_hom,
    asIso_inv,IsIso.hom_inv_id_assoc]
  exact ((law r).generated J).reduce_factor (push (residue r))
    (fun X f => (push_zero r X f).mpr)

/-- The actual sheaf projection is surjective on sections over each open. -/
theorem representatives (X : (Opens Point)ᵒᵖ) :
    Function.Surjective ((((law r).generated J).project J).app X) := by
  intro s
  obtain ⟨f,h⟩ := push_onto (residue r) Ideal.Quotient.mk_surjective X
    ((quotientIso r).hom.app X s)
  refine ⟨f,((quotientIso r).app X).commRingCatIsoToRingEquiv.injective ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (quotient_map r) X) f).trans h

end SHIGURE.Triangle
