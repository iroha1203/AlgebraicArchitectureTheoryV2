import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeTerms

/-! # Reading the actual cone differential with its sign

Sign calculation for Proposition 13.7(4). Appendix C.1 gives
absolute terms concentrated in degree zero. The cone formula for a
map in any abelian category determines the sign before choosing bases.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
namespace SingleCone
variable {C : Type u} [Category.{v} C] [Abelian C] {M N : C} (f : M ⟶ N)

/-- The source object identifies with the term in degree minus one. -/
def minusOne : M ≅ (cone f).X (-1) :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 M).symm ≪≫ left f

/-- The target object identifies with the degree zero term. -/
def zero : N ≅ (cone f).X 0 :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 N).symm ≪≫ right f

/-- In the two indicated coordinates the differential is the original map. -/
theorem square : (minusOne f).hom ≫ (cone f).d (-1) 0 = f ≫ (zero f).hom := by
  have e := mappingCone.inl_v_d (atZero f) 0 (-1) 1 rfl rfl
  rw [(isZero_single_obj_X (ComplexShape.up ℤ) 0 M 1 (by decide)).eq_of_src
    ((mappingCone.inl (atZero f)).v _ _ _) 0,comp_zero,sub_zero] at e
  change (_ ≫ (mappingCone.inl (atZero f)).v 0 (-1) rfl) ≫ _ = _
  rw [Category.assoc,e,atZero,single_map_f_self]
  simp only [zero,right_hom,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc]

end SingleCone

end SHIGURE.Universal
