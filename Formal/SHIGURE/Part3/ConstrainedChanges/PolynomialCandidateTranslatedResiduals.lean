import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTranslatedFrameMatrix

/-! # Primitive coefficient tests for any translated GL

## Implementation notes

Apply Theorem 7.8 to the two actual models on the affine
refinement. The equations involve the GL entries themselves.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidateComparisonFrames SemanticChanges MvPolynomial

variable {X : Scheme.{u}} [IsAffine X] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds U.signature)
    (A : SheafPolynomialModel X S m d.toSheaf) (B : SheafPolynomialModel X U n e.toSheaf)
    (a : ∀ s, Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (b : ∀ t, Marked.freeModuleSheaf X (n t) ≅ B.str.carrier t)
    (i : Interpretation S U) (h : ∀ s, n (i.onSort s) = m s)
    (G : PolynomialBasisFamily Γ(X, ⊤) m)

local notation "H" => fun s => Iso.hom (frameGL (a s) (rankFrame (h s) (b (i.onSort s))) (G s))
local notation "M" => translatedMatrices i.onSort h G

omit [IsAffine X] in
/-- Theorem 8.6. The matrix of the map of the framed carriers
is exactly the array with the prescribed row indices. -/
theorem translatedMatrices_frame :
    freeChartCarrierMatricesEquiv m n A.str.carrier B.str.carrier a b i.onSort H = M := by
  funext s
  exact translatedFrameMatrix (a s) (b (i.onSort s)) (h s) (G s)

/-- Theorem 8.6. Both sets of primitive residuals vanish exactly
for the GLs giving an actual comparison of the two models. -/
theorem translated_preserves_iff :
    SheafPolynomialPreserves i A B H ↔
      (∀ f j ν, coeff ν (totalLinearResidual i (A.toChartNaturalModel d a)
        (B.toChartNaturalModel e b) M f j) = 0) ∧
      (∀ q j ν, coeff ν (quantityLinearResidual i (A.toChartNaturalModel d a)
        (B.toChartNaturalModel e b) M q j) = 0) := by
  refine (freeChart_preserves_iff d e A B a b i H).trans ?_
  change LinearPreservesAll i (A.toChartNaturalModel d a) (B.toChartNaturalModel e b)
    (freeChartCarrierMatricesEquiv m n A.str.carrier B.str.carrier a b i.onSort H).toNatural ↔ _
  rw [translatedMatrices_frame d e A B a b i h G]
  exact linearPreservesAll_iff_coeff_zero i _ _ M

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
