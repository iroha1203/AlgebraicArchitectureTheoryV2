import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Reading the translation variables of Section 12.4

## Implementation notes

The coordinate index is fixed over k. Choosing a new basis separately
after each evaluation would obscure compatibility with composition, and
the functional on a relation module need not be a ring map.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Chart
variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  [Module.Free k A] [Module.Finite k A]

/-- The chosen coordinates also work over a zero base ring, where every
module and every tuple over the ring is a subsingleton. -/
def basis : Module.Basis (Fin (Module.finrank k A)) k A := by
  classical
  by_cases h : Nontrivial k
  · exact Module.finBasis k A
  · letI : Subsingleton k := (subsingleton_or_nontrivial k).resolve_right h
    letI := Module.subsingleton k A
    exact Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _)

variable (N : Type w) [AddCommGroup N] [Module k N]

/-- Read any coefficient module in the chosen basis of the original vertex. -/
def read : N ⊗[k] A ≃ₗ[k] (Fin (Module.finrank k A) → N) :=
  ((basis k A).equivFun.lTensor N).trans
    ((TensorProduct.piRight k k N (fun _ : Fin (Module.finrank k A) => k)).trans
      (LinearEquiv.piCongrRight fun _ => TensorProduct.rid k N))

/-- An elementary tensor has the coordinates of its second factor scaled
by the first factor. -/
theorem read_pure (x : N) (a : A) (i : Fin (Module.finrank k A)) :
    read k A N (x ⊗ₜ[k] a) i = (basis k A).equivFun a i • x := rfl

variable {N} {D : Type t} [AddCommGroup D] [Module k D]

/-- The same coordinate formula applies to evaluations and to linear
functionals on the relations. -/
theorem read_map (f : N →ₗ[k] D) (z : N ⊗[k] A) (i : Fin (Module.finrank k A)) :
    read k A D (f.rTensor A z) i = f (read k A N z i) := by
  induction z with
  | zero => simp only [map_zero,Pi.zero_apply]
  | tmul x a => rw [LinearMap.rTensor_tmul,read_pure,read_pure,map_smul]
  | add x y hx hy => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,map_add]

end Chart

end SHIGURE.AffineReduction
