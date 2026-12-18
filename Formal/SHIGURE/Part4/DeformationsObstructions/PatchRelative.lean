import Formal.SHIGURE.Part4.DeformationsObstructions.PatchOpen
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchOpenChange

/-! # Arbitrary base change for the unlocalized chart of Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Fitting PrimeSpectrum
variable {B : Type u} [CommRing B] {V : Type v} [Fintype V] {n : ℕ}
  (F : Fin n → MvPolynomial V B)
  (C : Type w) (D : Type t) [CommRing C] [CommRing D]
  [Algebra B C] [Algebra B D] [Algebra (Base F) D] [Algebra C D]
  [IsScalarTower B (Base F) D] [IsScalarTower B C D] [hp : Algebra.IsPushout B C (Base F) D]
include hp

/-- The actual differentials of a pushout of A₀ are finitely presented. -/
theorem relative_finite : Module.FinitePresentation D (KaehlerDifferential C D) := by
  letI := finite F
  exact after B C (Base F) D

/-- The new ideal is computed by extending the original one. -/
theorem relative_ideal (s : ℕ) :
    letI := relative_finite F C D
    fittingIdeal D (KaehlerDifferential C D) s =
      Ideal.map (algebraMap (Base F) D) (ideal F s) := by
  letI := finite F
  exact base_change B C (Base F) D s

/-- The Fitting open after base change is the preimage of the original
Fitting open at any index s. When Fintype.card V = n + s, the theorem
`cover` identifies that original open with the union of the charts
of Theorem 12.21(3). -/
theorem relative_open (s : ℕ) :
    letI := relative_finite F C D
    comap (algebraMap (Base F) D) ⁻¹' locus F s =
      (zeroLocus (fittingIdeal D (KaehlerDifferential C D) s))ᶜ := by
  letI := finite F
  exact open_change B C (Base F) D s

end SHIGURE.SmoothPatch
