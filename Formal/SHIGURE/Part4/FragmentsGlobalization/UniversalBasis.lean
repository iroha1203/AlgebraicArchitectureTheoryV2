import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalExtraction

/-! # The countable free conormal module of Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero

/-- Reading each linear coefficient detects every finite linear relation. -/
theorem independent : LinearIndependent A classAt := by
  rw [linearIndependent_iff']
  intro s r h i hi
  have e := congrArg (extract i) h
  simp only [map_sum,map_smul,extract_class,map_zero,smul_eq_mul] at e
  simpa [mul_ite,hi] using e

/-- The conormal basis in the free presentation used for the obstruction class. -/
def conormalBasis : Module.Basis ℕ A G.toExtension.Cotangent :=
  Module.Basis.mk independent (by rw [spanning])

/-- The basis keeps the specified sign of each relation. -/
theorem basis_apply (n : ℕ) : conormalBasis n = classAt n :=
  Module.Basis.mk_apply _ _ _

end SHIGURE.Universal
