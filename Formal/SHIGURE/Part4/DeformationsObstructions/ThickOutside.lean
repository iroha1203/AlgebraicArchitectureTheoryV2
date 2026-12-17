import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelative
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Coordinates outside the fixed cells (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Core
variable {k : Type u} [CommRing k] {I : Type w} (A : I → ModuleCat.{v} k) (U : Set I)

/-- Removing fixed coordinates is a linear equivalence. Extension by zero
gives its inverse without any flatness assumption. -/
def outside : vanishOn A U ≃ₗ[k] (∀ i : ↥(Uᶜ), A i.val) := by
  classical
  exact
    { toFun := fun x i => x.val i.val
      invFun := fun y => ⟨fun i => if h : i ∈ U then 0 else y ⟨i,h⟩,
        fun i hi => dif_pos hi⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        by_cases e : i ∈ U
        · exact (dif_pos e).trans (x.property i e).symm
        · exact dif_neg e)
      right_inv := fun y => funext fun i => dif_neg i.property
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Evaluation of the outside coordinates uses the original names. -/
theorem outside_apply (x : vanishOn A U) (i : ↥(Uᶜ)) :
    outside A U x i = x.val i.val := rfl

variable (N : Type t) [AddCommGroup N] [Module k N]

/-- Coefficient extension of the individual cell modules. -/
abbrev withCoeffs (i : I) := ModuleCat.of k (A i ⊗[k] N)

/-- For a finite family the coefficient module commutes with the dependent product. -/
def spread [Finite I] :
    (∀ i, A i) ⊗[k] N ≃ₗ[k] (∀ i, withCoeffs A N i) := by
  classical
  letI := Fintype.ofFinite I
  exact (TensorProduct.comm k _ N).trans
    ((TensorProduct.piRight k k N (fun i => A i)).trans
      (LinearEquiv.piCongrRight fun i => TensorProduct.comm k N (A i)))

/-- On pure tensors each entry receives the same coefficient. -/
theorem spread_pure [Finite I] (x : ∀ i, A i) (m : N) (i : I) :
    spread A N (x ⊗ₜ[k] m) i = x i ⊗ₜ[k] m := rfl

end Core

end SHIGURE.AffineReduction
