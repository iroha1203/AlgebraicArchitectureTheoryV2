import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedTestMatrix

/-! # Two fixed names on the actual changed base D(6)

## Implementation notes

Read the two names on the same parameter carrier in the negative
ambient frame from D(3). The coefficient square uses the given
localization map, followed by the identity test on D(6).
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- The coefficient map for the example of Theorem 8.6. -/
private def six : Over.mk overlapMap ⟶ integral := Over.homMk overlapMap (Category.comp_id _)

/-- The negative ambient frame in the original chart of Definition 8.5. -/
private def old : diagram.OriginalAffineTest (R := Localization.Away (3 : ℤ)) three.map :=
  ⟨three.frame, three.frame_shared⟩

/-- Pull the given test to the new base by the actual square of Theorem 8.6. -/
private def changed : (diagram.pullback six).OriginalAffineTest (R := OverlapRing) (𝟙 overlapScheme) :=
  diagram.coefficientSquareTest six (𝟙 overlapScheme) three.map overlapToThree
    (overlapToThree_triangle.trans (Category.id_comp overlapMap).symm) old

/-- On the changed base in Theorem 8.6 each fixed identification
has the prescribed sign relative to the negative ambient frame. -/
theorem changedFixed_sign (b : spec.FixedBlock) :
    (diagram.pullback six).testFixedSection b () changed =
      (-1 : RankOneGL Γ(overlapScheme, ⊤)) * markSign Γ(overlapScheme, ⊤) b := by
  let a : diagram.AffineChartLeg overlapMap := ⟨three, overlapToThree, overlapToThree_triangle⟩
  unfold changed
  rw [diagram.coefficientSquareTest_fixedSection, diagram.testFixedSection_eq]
  exact (diagram.chartFixedGLOn_pullback a b ()).symm.trans
    ((diagram.chartFixedGLOn_chartMatrix a b ()).trans (threeMatrix overlapToThree overlapToThree_triangle b))

/-- Confusing the two fixed names of Definition 8.5 changes a
matrix entry even after the coefficient change of Theorem 8.6. -/
theorem changedFixed_distinct :
    (diagram.pullback six).testFixedSection .positive () changed ≠
      (diagram.pullback six).testFixedSection .negative () changed := by
  rw [changedFixed_sign, changedFixed_sign, markSign, markSign, mul_one, neg_mul_neg, one_mul]
  intro eqn
  let φ := overlapToRational.comp (Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom
  have read := congrArg (fun G : RankOneGL Γ(overlapScheme, ⊤) => φ (G.val 0 0)) eqn
  have bad : (-1 : ℚ) = 1 := by
    simpa only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one] using read
  exact (by norm_num : (-1 : ℚ) ≠ 1) bad

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
