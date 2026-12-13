import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # An incompatible GL on the original quadratic overlap -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples

/-- First index for the overlap test of Theorem 8.6. The chart inverting two supplies one leg of the
D(6) test for the parameter sign. -/
private abbrev twoIndex : localCover.I₀ := (0 : Fin 2)
/-- Second index for the overlap test of Theorem 8.6. The chart inverting three supplies the other
leg used to compare signs at the rational point. -/
private abbrev threeIndex : localCover.I₀ := (1 : Fin 2)

/-- The actual D(6) test of the double overlap uses the original two
localization maps. -/
private def crossOverlapTest : overlapScheme ⟶ (overlapTest twoIndex threeIndex).left :=
  pullback.lift overlapToTwo overlapToThree
    (overlapToTwo_triangle.trans overlapToThree_triangle.symm)

/-- Evaluate sections on the actual mixed overlap through its D(6) chart and the rational point. -/
private def crossOverlapRational : OverlapSections twoIndex threeIndex →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      crossOverlapTest.appTop.hom)

/-- Evaluate the sole matrix entry at the rational point to distinguish the two specified signs. -/
private theorem rankOneIdentity_ne_neg {R : Type} [CommRing R] (f : R →+* ℚ) :
    (1 : Matrix.GeneralLinearGroup (Fin 1) R) ≠ -1 := by
  intro h
  have oneEntry : (1 : Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by
    simp
  have negEntry :
      ((-1 : Matrix.GeneralLinearGroup (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 = -1 := by
    rw [Units.val_neg, Units.val_one, Matrix.neg_apply, oneEntry]
  have read := congrArg (fun G : Matrix.GeneralLinearGroup (Fin 1) R =>
    f ((G : Matrix (Fin 1) (Fin 1) R) 0 0)) h
  have contradiction : (1 : ℚ) = -1 := by
    simpa only [Units.val_one, oneEntry, negEntry, map_one, map_neg] using read
  exact (by norm_num : (1 : ℚ) ≠ -1) contradiction

/-- Negation is invertible on the rank-one parameter carrier, but the
original shared-sort condition requires the identity on this D(2), D(3)
overlap. The rational test through D(6) detects their difference. -/
theorem originalOverlap_rejects_parameterSign :
    letI : Algebra ℤ (OverlapSections twoIndex threeIndex) :=
      SHIGURE.globalSectionsAlgebra (overlapTest twoIndex threeIndex)
    ¬ ∃ c : OriginalOverlapComparison twoIndex threeIndex,
      c.matrices homEdge.1 ActualModelExamples.SortName.parameter = -1 := by
  letI : Algebra ℤ (OverlapSections twoIndex threeIndex) :=
    SHIGURE.globalSectionsAlgebra (overlapTest twoIndex threeIndex)
  rintro ⟨c, bad⟩
  have shared : ActualModelExamples.SortName.parameter ∈ quadraticSpec.sharedSorts homEdge :=
    ⟨false, rfl⟩
  have one := c.shared_source homEdge ActualModelExamples.SortName.parameter shared
  exact rankOneIdentity_ne_neg crossOverlapRational (one.symm.trans bad)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
