import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRelative
import Mathlib.Data.ZMod.Basic

/-! # Changing the base from integers to characteristic two in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Fitting TensorProduct

namespace Test
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {V : Type} [Fintype V] {n : ℕ} (F : Fin n → MvPolynomial V ℤ)

/-- Reduce the whole presentation modulo two without any regularity
hypothesis on the equations or on their reductions. -/
theorem mod_two (s : ℕ) :
    let D := ZMod 2 ⊗[ℤ] Base F
    letI := relative_finite F (ZMod 2) D
    fittingIdeal D (KaehlerDifferential (ZMod 2) D) s =
      Ideal.map (algebraMap (Base F) D) (ideal F s) :=
  relative_ideal F (ZMod 2) _ s

end Test

end SHIGURE.SmoothPatch
