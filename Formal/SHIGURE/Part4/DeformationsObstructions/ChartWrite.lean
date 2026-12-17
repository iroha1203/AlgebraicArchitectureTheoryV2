import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasis

/-! # Substituting the coordinates of Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Chart
variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  [Module.Free k A] [Module.Finite k A]

variable {N : Type w} [AddCommGroup N] [Module k N]
  {D : Type t} [AddCommGroup D] [Module k D]

/-- Recovering the translation from variables commutes with substitution. -/
theorem write_map (f : N →ₗ[k] D) (z : Fin (Module.finrank k A) → N) :
    f.rTensor A ((read k A N).symm z) = (read k A D).symm (fun i => f (z i)) := by
  apply (read k A D).injective
  funext i
  rw [read_map,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- A face equation can be imposed coordinate by coordinate. -/
theorem read_zero_iff (z : N ⊗[k] A) :
    (∀ i, read k A N z i = 0) ↔ z = 0 := by
  rw [← (read k A N).map_eq_zero_iff,funext_iff]
  rfl

/-- Even when the coefficient module is not free, injectivity can be
checked separately in the original vertex coordinates. -/
theorem faithful (f : N →ₗ[k] D) (hf : Function.Injective f) :
    Function.Injective (f.rTensor A) := by
  intro x y h
  apply (read k A N).injective
  funext i
  apply hf
  rw [← read_map,← read_map,h]

end Chart

end SHIGURE.AffineReduction
