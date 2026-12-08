import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineExtra

/-! # Original extra equations, unit values and inverse coordinates together -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates MvPolynomial

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)
    {Y : Scheme.{u}} [IsAffine Y] (r : cover.I₀) (f : Y ⟶ cover.X r)

/-- The original extra conditions on the raw coefficients and maps read
from the actual descended object at the given affine test. -/
def affineTestExtraConditions : Prop :=
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
    (affineTestOver (T := T) (cover := cover) r f)
  (∀ i : P.EquationName, aeval (D.affineTestRawData r f).coordinates (P.extraEquation i) = 0) ∧
    (∀ i : P.UnitName,
      let value := aeval (D.affineTestRawData r f).coordinates (P.unitValue i)
      let inverse := P.chart.extendedPoint (D.affineTestChartPoint r f) (.inr (P.unitEnumeration i))
      IsUnit value ∧ inverse * value = 1 ∧ D.affineTestUnitInverse r f i = inverse)

/-- The actual affine test recovers all originally prescribed extra
equations, unit values and chart inverses. -/
theorem affineTestExtraConditions_hold : D.affineTestExtraConditions r f := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
    (affineTestOver (T := T) (cover := cover) r f)
  exact ⟨D.affineTest_extra_eq_zero r f, fun i =>
    ⟨D.affineTest_value_isUnit r f i, D.affineTest_unitInverse_recovers r f i⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
