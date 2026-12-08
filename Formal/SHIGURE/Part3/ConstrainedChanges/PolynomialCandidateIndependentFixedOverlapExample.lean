import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleCharts

/-! # The original D(2) × D(3) geometric overlap distinguishes the two fixed names -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open RealizationFamilies ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- The literal fiber product of the two original affine maps. -/
private abbrev pair := pullback two.map three.map
/-- The actual projection from the geometric overlap to D(2). -/
private abbrev left : diagram.AffineChartLeg (diagram.chartOverlapBase two three) :=
  diagram.chartOverlapLeft two three
/-- The actual projection from the geometric overlap to D(3). -/
private abbrev right : diagram.AffineChartLeg (diagram.chartOverlapBase two three) :=
  diagram.chartOverlapRight two three

/-- The original D(2) chart matrix restricted along the first fiber-product projection. -/
def leftMatrix (f : spec.FixedBlock) : RankOneGL Γ(pair, ⊤) :=
  Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients left)
    ((diagram.affineFixedIdentificationMatrices two f).matrices ())

/-- The original D(3) chart matrix restricted along the second fiber-product projection. -/
def rightMatrix (f : spec.FixedBlock) : RankOneGL Γ(pair, ⊤) :=
  Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients right)
    ((diagram.affineFixedIdentificationMatrices three f).matrices ())

/-- The first actual coefficient restriction reads the same named sign. -/
private theorem left_read (f : spec.FixedBlock) : leftMatrix f = markSign Γ(pair, ⊤) f := by
  unfold leftMatrix
  exact twoMatrix left.hom left.over f

/-- The second actual coefficient restriction reads the signed D(3) matrix. -/
private theorem right_read (f : spec.FixedBlock) :
    rightMatrix f = (-1 : RankOneGL Γ(pair, ⊤)) * markSign Γ(pair, ⊤) f := by
  unfold rightMatrix
  exact threeMatrix right.hom right.over f

/-- Both fixed names satisfy the actual geometric equation and its inverse
on the same literal D(2), D(3) chart overlap. -/
theorem namedFixed_geometric_overlap (f : spec.FixedBlock) :
    type_of% (diagram.fixedIdentification_geometric_overlap two three f ()) :=
  diagram.fixedIdentification_geometric_overlap two three f ()

/-- The two original fixed names give respectively (1, −1) and (−1, 1)
on the two projections. -/
theorem namedFixed_geometric_overlap_signs :
    leftMatrix .positive = 1 ∧ rightMatrix .positive = -1 ∧
      leftMatrix .negative = -1 ∧ rightMatrix .negative = 1 := by
  refine ⟨left_read .positive, ?_, left_read .negative, ?_⟩
  · rw [right_read, markSign, mul_one]
  · rw [right_read, markSign, neg_mul_neg, one_mul]

/-- The actual D(6) localization test into the literal chart fiber product,
using its original maps to D(2) and D(3). -/
def overlapTest : overlapScheme ⟶ pair :=
  pullback.lift overlapToTwo overlapToThree (overlapToTwo_triangle.trans overlapToThree_triangle.symm)

/-- Use the actual D(6) test and its rational point on coefficients. -/
private def overlapRational : Γ(pair, ⊤) →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp overlapTest.appTop.hom)

/-- The rational test distinguishes the two signs in the actual overlap ring. -/
private theorem negative_ne_positive : (-1 : RankOneGL Γ(pair, ⊤)) ≠ 1 := by
  intro h
  have read := congrArg (fun G : RankOneGL Γ(pair, ⊤) => overlapRational (G.val 0 0)) h
  have impossible : (-1 : ℚ) = 1 := by
    simpa only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one]
      using read
  exact (by norm_num : (-1 : ℚ) ≠ 1) impossible

/-- The right projection reads distinct matrices for the two original names. -/
private theorem rightNames_distinct : rightMatrix .positive ≠ rightMatrix .negative := by
  obtain ⟨_, positive, _, negative⟩ := namedFixed_geometric_overlap_signs
  rw [positive, negative]
  exact negative_ne_positive

/-- Replacing the right-hand side of a valid comparison by a different element makes it fail. -/
private theorem wrong_rhs_of_eq {W : Type*} {lhs rhs wrong : W}
    (h : lhs = rhs) (different : rhs ≠ wrong) : lhs ≠ wrong :=
  fun bad => different (h.symm.trans bad)

/-- Substituting the other lawful named mark on the second projection
breaks the original geometric fixed square on the actual D(6) test. -/
theorem namedFixed_geometric_overlap_wrong_mark :
    type_of% (wrong_rhs_of_eq (namedFixed_geometric_overlap .positive).1 rightNames_distinct) :=
  wrong_rhs_of_eq (namedFixed_geometric_overlap .positive).1 rightNames_distinct

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
