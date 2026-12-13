import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineParameter

/-! # Extra conditions on the actual descended chart coordinates

The coordinates consist of the recovered original primitives and arrows,
with the actual global parameter maps read on the same frames. The finite
extra equations and inverse conditions are evaluated on these coordinates.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open MvPolynomial

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} [IsAffine Y] (r : cover.I₀) (f : Y ⟶ cover.X r)

/-- Read the independent raw array from the actual descended primitives,
generators, and parameter maps on a test in its recovered frames. -/
noncomputable def affineTestRawData : P.RawData Γ(Y, ⊤) where
  coefficients a :=
    let model := D.affineTestDescendedModel r f a
    let frame := D.affineTestFrame r f a
    let read : NaturalModel Γ(Y, ⊤) (P.theory a) (P.rank a) :=
      SheafPolynomialModel.toChartNaturalModel (X := Y) (T := P.theory a) (rank := P.rank a)
        (P.degree a) model frame
    let bounded : NaturalStructure.HasDegreeBounds (R := Γ(Y, ⊤))
        (sig := P.signature a) (rank := P.rank a) (P.degree a) read.val :=
      SheafPolynomialModel.toChartNaturalModel_bounded (X := Y) (T := P.theory a)
        (rank := P.rank a) (P.degree a) model frame
    (boundedPrimitivePolynomialEquiv (R := Γ(Y, ⊤)) (sig := P.signature a)
      (rank := P.rank a) (P.degree a)).symm ⟨read.val, bounded⟩
  matrices h := (freeChartChangeEquiv (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
    (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
    (D.affineTestDescendedModel r f h.1) (D.affineTestDescendedModel r f h.2.1)
    (D.affineTestFrame r f h.1) (D.affineTestFrame r f h.2.1)
    (P.interpretation h) (D.affineTestDescendedChange r f h)).val.matrices
  parameters p j := freeChartLinearMapMatrixEquiv (Iso.refl _)
    (D.affineTestFrame r f (P.parameterVertex p) (P.parameterSort p))
    (D.affineTestDescendedParameter r f p) j 0

omit [IsAffine Y] in
/-- Read a retained parameter after an affine test map by applying its ring map entrywise to the
chart value in Theorem 8.6. -/
private theorem affineTestCandidate_parameter (p : P.Parameter)
    (j : Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) :
    letI : Algebra k Γ(Y, ⊤) :=
      SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    (D.affineTestCandidate r f).data.parameters p j =
      f.appTop.hom ((D.chartNativeData r).parameters p j) := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(Y, ⊤) :=
    SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let μ := affineTestCoefficientMap (T := T) (cover := cover) r f
  let x := (D.chartNativeData r).parameters p j
  have parameter : (D.affineTestCandidate r f).data.parameters p j = μ.toRingHom x := rfl
  exact parameter.trans (congrArg (fun g : Γ(cover.X r, ⊤) →+* Γ(Y, ⊤) => g x)
    (affineTestCoefficientMap_toRingHom (T := T) (cover := cover) r f))

/-- All original coordinates are recovered after restriction to an affine
test with the actual C2 counit. -/
theorem affineTestRawData_recovers :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    D.affineTestRawData r f = (D.affineTestCandidate r f).data := by
  letI := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let c := D.affineTestCandidate r f
  apply PolynomialDiagramSpec.RawData.ext
  · funext a
    change (boundedPrimitivePolynomialEquiv (P.degree a)).symm _ = c.data.coefficients a
    apply (boundedPrimitivePolynomialEquiv (P.degree a)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact congrArg (fun model : NaturalModel Γ(Y, ⊤) (P.theory a) (P.rank a) => model.val)
      (D.affineTestModel_read r f a)
  · funext h
    change (freeChartChangeEquiv (P.degree h.1) (P.degree h.2.1)
      (D.affineTestDescendedModel r f h.1) (D.affineTestDescendedModel r f h.2.1)
      (D.affineTestFrame r f h.1) (D.affineTestFrame r f h.2.1)
      (P.interpretation h) (D.affineTestDescendedChange r f h)).val.matrices = c.data.matrices h
    rw [D.affineTestChange_read r f h]
    exact StateMatrices.matrices_toNatural _
  · funext p j
    exact (D.affineTestParameter_recovers r f p j).trans
      (affineTestCandidate_parameter D r f p j).symm

/-- The complete finite chart is reconstructed from the coefficients that
were read on the actual descended model and its retained maps. -/
noncomputable def affineTestChartPoint :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
      (affineTestOver (T := T) (cover := cover) r f)
    P.chart.Point (R := Γ(Y, ⊤)) := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
    (affineTestOver (T := T) (cover := cover) r f)
  refine ⟨(P.chartRawEquiv Γ(Y, ⊤)).symm (D.affineTestRawData r f), ?_⟩
  rw [D.affineTestRawData_recovers r f]
  exact (P.chartPointCandidateEquiv.symm (D.affineTestCandidate r f)).property

/-- The entire reconstructed chart point, and hence every finite chart
equation, recovers the actual restriction of the original affine point. -/
theorem affineTestChartPoint_recovers :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
      (affineTestOver (T := T) (cover := cover) r f)
    D.affineTestChartPoint r f = P.chartPointCandidateEquiv.symm (D.affineTestCandidate r f) := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra
    (affineTestOver (T := T) (cover := cover) r f)
  apply Subtype.ext
  exact congrArg (P.chartRawEquiv Γ(Y, ⊤)).symm (D.affineTestRawData_recovers r f)

/-- The finite extra equations vanish on the actual descended data in the
recovering frames of the original chart. -/
theorem affineTest_extra_eq_zero (i : P.EquationName) :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    aeval (D.affineTestRawData r f).coordinates (P.extraEquation i) = 0 := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  rw [D.affineTestRawData_recovers r f]
  exact (D.affineTestCandidate r f).equations i

/-- The unit predicate holds on the actual recovered C2 readout. -/
theorem affineTest_value_isUnit (i : P.UnitName) :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    IsUnit (aeval (D.affineTestRawData r f).coordinates (P.unitValue i)) := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  rw [D.affineTestRawData_recovers r f]
  let c := D.affineTestCandidate r f
  exact isUnit_iff_exists_inv'.mpr ⟨c.unitInverse i, c.unitEquation i⟩

/-- Compute the inverse of the polynomial value read on the actual
restricted model, generator and parameter maps. -/
noncomputable def affineTestUnitInverse (i : P.UnitName) : Γ(Y, ⊤) :=
  ((D.affineTest_value_isUnit r f i).unit⁻¹ : Units Γ(Y, ⊤)).val

/-- The original affine-chart inverse, after coefficient change, is the
inverse computed from the actual descended affine test. -/
theorem affineTest_unitInverse_recovers (i : P.UnitName) :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    let x := aeval (D.affineTestRawData r f).coordinates (P.unitValue i)
    let y := P.chart.extendedPoint (D.affineTestChartPoint r f) (.inr (P.unitEnumeration i))
    y * x = 1 ∧ D.affineTestUnitInverse r f i = y := by
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let c := D.affineTestCandidate r f
  let p := D.affineTestChartPoint r f
  have inv := P.chartPoint_unitInverse p i
  have point : P.chartPointCandidateEquiv p = c :=
    (congrArg P.chartPointCandidateEquiv (D.affineTestChartPoint_recovers r f)).trans
      (P.chartPointCandidateEquiv.apply_symm_apply c)
  rw [point] at inv
  have product : c.unitInverse i * aeval (D.affineTestRawData r f).coordinates (P.unitValue i) = 1 := by
    rw [D.affineTestRawData_recovers r f]
    exact c.unitEquation i
  change P.chart.extendedPoint p (.inr (P.unitEnumeration i)) * _ = 1 ∧
    D.affineTestUnitInverse r f i = P.chart.extendedPoint p (.inr (P.unitEnumeration i))
  rw [← inv]
  exact ⟨product,
    (D.affineTest_value_isUnit r f i).mul_right_cancel
      ((D.affineTest_value_isUnit r f i).val_inv_mul.trans product.symm)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
