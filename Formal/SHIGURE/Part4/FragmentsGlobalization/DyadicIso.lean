import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicZero
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolGlobal

/-! # The additive comparison with the actual cohomology of the protocol -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

open CountableTower Protocol.Prefix

/-- Factor the class map through the cokernel of the doubling shift. -/
def fromSequence : LimOne (M := fun _ => ℤ) (doubling ℤ) →ₗ[ℤ] Classes :=
  (LinearMap.range (shiftDifference (M := fun _ => ℤ) (doubling ℤ))).liftQ
    classOf.toIntLinearMap fun a h => (zero_iff a).mpr
      (by rw [Submodule.Quotient.mk_eq_zero]; exact h)

/-- The free resolution computes precisely the same obstruction group. -/
def iso : LimOne (M := fun _ => ℤ) (doubling ℤ) ≃ₗ[ℤ] Classes := by
  apply LinearEquiv.ofBijective fromSequence
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (zero_iff a).mp hx
  · intro q
    obtain ⟨a,rfl⟩ := surjective q
    exact ⟨Submodule.Quotient.mk a,rfl⟩

/-- Compare actual H¹ of D with Ext¹ of the localization. -/
def comparison : globalComplex.homology 1 ≃ₗ[ℤ] Classes :=
  quotientIso.symm.trans iso

/-- The image of every specified class is the class of its extension. -/
theorem comparison_apply (a : ℕ → ℤ) :
    comparison (classMap a) = (Extension.short_exact a).extClass := by
  rw [← quotient_apply,comparison,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,← class_eq]
  rfl

end ExtComparison

end SHIGURE.Dyadic
