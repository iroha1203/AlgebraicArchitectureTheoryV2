import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafCoverChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafExample
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # Signed local frames and the residuals on D(2) and D(3) -/

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

namespace ArithmeticSheafExample

open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
  CategoryTheory.Limits

/-- Both members of the original integer cover are spectra of localizations. -/
local instance localizationAffine (i : localCover.I₀) : IsAffine (localCover.X i) := by
  change IsAffine (localScheme i)
  unfold localScheme
  split <;> infer_instance

/-- The rank-one frames on D(2) and D(3) use the original sign change on the second state. -/
def localizationFrame (i : localCover.I₀) (s : signature.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (localCover.X i) 1 ≅
      (globalModel.pullback (localCover.f i)).str.carrier s :=
  coproductUniqueIso (fun _ : ULift (Fin 1) => unitModule (localCover.X i)) ≪≫
    (unitModulePullbackIso (localCover.f i)).symm ≪≫ localFrame i s

/-- These two arithmetic terms use only the shared state line of the quadratic and zero models. -/
theorem quadratic_law_iff (n : ℤ) :
    globalModel.str.SatisfiesLaw (Int.castRingHom _) (law n) ↔
      (SheafPolynomialBasicExamples.zeroStructure SheafPolynomialBasicExamples.base).SatisfiesLaw
        (Int.castRingHom _) (law n) := by
  simp only [SheafPolynomialStructure.SatisfiesLaw, CarrierArithmetic.Satisfies, law,
    CarrierArithmetic.value]
  rfl

/-- In the two different local frames all doubling coefficients vanish, while
the same residual test detects a nonzero coefficient for x + x = x. -/
theorem localization_coefficients :
    let N := fun i => (globalModel.pullback (localCover.f i)).str.toChartNaturalStructure
      (fun _ => 1) ⟨quadraticBounds.total, quadraticBounds.quantity⟩
      (globalModel.pullback (localCover.f i)).bounded (localizationFrame i)
    let c := fun i => (localCover.f i).appTop.hom.comp (Int.castRingHom _)
    (∀ i j m, MvPolynomial.coeff m ((N i).arithmeticResidual (c i) (law 2) j) = 0) ∧
    (∃ i j m, MvPolynomial.coeff m ((N i).arithmeticResidual (c i) (law 1) j) ≠ 0) := by
  have h (n : ℤ) := globalModel.satisfiesLaw_iff_cover_coeff_zero
    (Int.castRingHom _) localCover localizationFrame (law n)
  constructor
  · exact (h 2).mp ((quadratic_law_iff 2).mpr positive)
  · have bad := mt (h 1).mpr (mt (quadratic_law_iff 1).mp negative)
    simpa only [not_forall] using bad

end ArithmeticSheafExample
end SHIGURE.PolynomialRealizations
