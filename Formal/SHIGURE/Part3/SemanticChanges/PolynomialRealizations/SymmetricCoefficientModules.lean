import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreePieces
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The intrinsic finite-degree coefficient modules of Proposition 7.9

Both the input dual and the output module are the original modules. No
basis, array, natural map or classification result is an input field.
-/

universe u v w
noncomputable section
open scoped TensorProduct
namespace SHIGURE.PolynomialRealizations

variable (R : Type u) [CommRing R] (E : Type v) [AddCommGroup E] [Module R E]
  (F : Type w) [AddCommGroup F] [Module R F]

/-- The finite direct sum of actual symmetric powers of the original input dual. -/
abbrev BoundedSymmetricDual (d : ℕ) :=
  DirectSum (Fin (d + 1)) (fun i => SymmetricDegree R (Module.Dual R E) i.val)

/-- The required intrinsic coefficient module, with an independent output module. -/
abbrev SymmetricCoefficientModule (d : ℕ) :=
  F ⊗[R] BoundedSymmetricDual R E d

end SHIGURE.PolynomialRealizations
