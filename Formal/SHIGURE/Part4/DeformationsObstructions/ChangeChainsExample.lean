import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorExamples
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! # The comparison criterion before and after extension (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange
open scoped nonZeroDivisors

/-- The nonclassical self-intersection at two becomes classical over the rationals. -/
theorem rational_self :
    ¬ QuasiIso (comparison even even) ∧
      QuasiIso (comparison (imageIdeal ℚ even) (imageIdeal ℚ even)) := by
  refine ⟨even_self, (comparison_iff _ _).mpr fun n => ?_⟩
  let M := factor (imageIdeal ℚ even)
  letI : Module.Flat ℚ M := inferInstanceAs (Module.Flat ℚ M)
  exact tor_flat M M n

/-- The extra positive homology over the integers dies upon extension. -/
theorem rational_homology (n : ℕ) :
    Limits.IsZero ((extend ℤ ℚ).obj (tor (factor even) (factor even) (n+1))) := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
  exact (quotientTorIso ℚ even even (n+1)).isZero_iff.mpr
    ((comparison_iff _ _).mp rational_self.2 n)

end SHIGURE.LawIntersection
