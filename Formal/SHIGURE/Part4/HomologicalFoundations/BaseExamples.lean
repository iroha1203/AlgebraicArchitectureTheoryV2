import Formal.SHIGURE.Part4.HomologicalFoundations.BaseChain
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyExamples
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic

/-! # Nonflat coefficients for the first comparison of C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory AlgebraicTopology PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The induced comparison to the normalized model still kills
nonzero chains in every positive degree. -/
theorem lowerComparison_not_injective [Nontrivial A] (n : ℕ) :
    ¬ Function.Injective ((lowerComparison f).f (n+1)) := by
  intro hi
  apply lowerProjection_not_injective f n
  intro x y he
  apply hi
  simp only [lowerComparison, HomologicalComplex.comp_f, ModuleCat.comp_apply, he]

/-- Reduction modulo two is not flat. The comparison is a quasi-isomorphism
although it is not injective on the positive chain terms. -/
theorem lowerComparison_mod_two :
    let f : (CommAlgCat.of ℤ ℤ) →ₐ[ℤ] (CommAlgCat.of ℤ (ZMod 2)) :=
      Algebra.ofId ℤ (ZMod 2)
    (¬ Module.Flat ℤ (ZMod 2)) ∧ QuasiIso (lowerComparison f) ∧
      ∀ n : ℕ, ¬ Function.Injective ((lowerComparison f).f (n+1)) := by
  intro g
  refine ⟨?_, lowerComparison_quasiIso g, lowerComparison_not_injective g⟩
  intro h
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2)
    (IsRegular.of_ne_zero (show (2 : ℤ) ≠ 0 by decide))
  exact one_ne_zero (hi (a₁ := 1) (a₂ := 0) (by decide))

end SHIGURE.Transitivity
