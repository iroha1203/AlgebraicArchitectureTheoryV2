import Formal.SHIGURE.Part2.Tensor.PartialOperations
import Mathlib.Data.ZMod.Basic

/-! # A raw unary partial value need not descend after coefficient change -/

open CategoryTheory SHIGURE.TensorRealization
open scoped TensorProduct

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

private abbrev carriers (_ : Unit) := ModuleCat.of ℤ ℤ
private abbrev input := InputTensor ℤ carriers [()]
private abbrev coordinate := singleArgumentEquiv carriers ()
private abbrev F := ZMod 2

/-- The even multiples of the unary input generator. -/
private def twice : ℤ →ₗ[ℤ] input := (2 : ℤ) • coordinate.symm.toLinearMap

private theorem twice_injective : Function.Injective twice := by
  intro a b same
  have read := congrArg coordinate same
  change coordinate ((2 : ℤ) • coordinate.symm a) =
    coordinate ((2 : ℤ) • coordinate.symm b) at read
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul] at read
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) read

private abbrev evenDomain : Submodule ℤ input := LinearMap.range twice
private def domainCoordinates : ℤ ≃ₗ[ℤ] evenDomain := LinearEquiv.ofInjective twice twice_injective

/-- The unary partial operation sends the even generator to (1). -/
private def evenValue : evenDomain →ₗ[ℤ] ℤ := domainCoordinates.symm.toLinearMap

private def marked : F ⊗[ℤ] evenDomain := (1 : F) ⊗ₜ[ℤ] domainCoordinates 1

private theorem marked_domain_zero : extendDomainMap F evenDomain.subtype marked = 0 := by
  have killed : evenDomain.subtype.baseChange F marked = 0 := by
    rw [marked, LinearMap.baseChange_tmul]
    change (1 : F) ⊗ₜ[ℤ] ((2 : ℤ) • coordinate.symm 1) = 0
    rw [← TensorProduct.smul_tmul, show (2 : ℤ) • (1 : F) = 0 by decide, TensorProduct.zero_tmul]
  change inputTensorBaseChange ℤ carriers F [()] (evenDomain.subtype.baseChange F marked) = 0
  rw [killed, map_zero]

private theorem marked_value_ne_zero : evenValue.baseChange F marked ≠ 0 := by
  intro same
  have read := congrArg (extendScalarSort (k := ℤ) F) same
  rw [marked, LinearMap.baseChange_tmul, evenValue, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, extendScalarSort_tmul, one_smul, map_zero] at read
  exact one_ne_zero read

/-- No linear value on the actual image of the extended unary domain can
agree with scalar extension of the original value at every representative. -/
theorem even_unary_value_does_not_descend :
    ¬ ∃ value : extendedDomain F evenDomain.subtype →ₗ[F] F ⊗[ℤ] ℤ,
      ∀ x, value ⟨extendDomainMap F evenDomain.subtype x, ⟨x, rfl⟩⟩ =
        evenValue.baseChange F x := by
  rintro ⟨value, agrees⟩
  have imageZero : (⟨extendDomainMap F evenDomain.subtype marked, ⟨marked, rfl⟩⟩ :
      extendedDomain F evenDomain.subtype) = 0 :=
    Subtype.ext marked_domain_zero
  have valueZero := agrees marked
  rw [imageZero, map_zero] at valueZero
  exact marked_value_ne_zero valueZero.symm

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
