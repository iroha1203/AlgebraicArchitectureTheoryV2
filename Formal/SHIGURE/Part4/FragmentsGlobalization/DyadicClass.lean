import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicNaturality
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicProjection
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-! # The class of the primitive extension from the free resolution -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

/-- The actual Ext group of the dyadic localization by the integers. -/
abbrev Classes := Ext (ModuleCat.of ℤ (Alternating.away 2)) (ModuleCat.of ℤ ℤ) 1

/-- Evaluate the connecting morphism of the free resolution at the row constants. -/
def classOf : (ℕ → ℤ) →+ Classes where
  toFun a := short_exact.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (Extension.evaluate a)))
    (add_zero 1)
  map_zero' := by
    rw [show Extension.evaluate 0 = 0 from map_zero (Finsupp.lift ℤ ℤ ℕ)]
    exact (congrArg (fun f : resolution.X₁ ⟶ ModuleCat.of ℤ ℤ =>
      short_exact.extClass.comp (Ext.mk₀ f) (add_zero 1)) (show ModuleCat.ofHom
        (0 : F ℤ →ₗ[ℤ] ℤ) = 0 from rfl)).trans (by rw [Ext.mk₀_zero,Ext.comp_zero])
  map_add' a c := by
    rw [show Extension.evaluate (a+c) = Extension.evaluate a + Extension.evaluate c from
      map_add (Finsupp.lift ℤ ℤ ℕ) a c]
    have h : ModuleCat.ofHom (Extension.evaluate a + Extension.evaluate c) =
        ModuleCat.ofHom (Extension.evaluate a) + ModuleCat.ofHom (Extension.evaluate c) := rfl
    rw [h,Ext.mk₀_add,Ext.comp_add]

/-- A morphism of short exact sequences with the original evaluation at the left. -/
def compare (a : ℕ → ℤ) : resolution ⟶ Extension.sequence a where
  τ₁ := ModuleCat.ofHom (Extension.evaluate a)
  τ₂ := ModuleCat.ofHom (Extension.sectionMap a)
  τ₃ := 𝟙 _
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x => (Extension.obstruction a x).symm)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => (Extension.quotient_section a x).symm)

/-- The chosen lifting computes exactly the categorical extension class. -/
theorem class_eq (a : ℕ → ℤ) :
    classOf a = (Extension.short_exact a).extClass := by
  refine (natural short_exact (Extension.short_exact a) (compare a)).trans ?_
  exact Ext.mk₀_id_comp _

end ExtComparison

end SHIGURE.Dyadic
