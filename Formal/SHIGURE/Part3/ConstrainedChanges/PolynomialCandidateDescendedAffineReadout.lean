import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineFramedReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineChartReadback

/-! # Original coefficient arrays from the actual descended affine test

The coefficient map here is the pullback on the original global sections.
The normalization uses Γ–Spec only at the scalar map; the model and
generator equalities are the whole actual counit equalities.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)

local notation "memberTest" => PolynomialEvaluationChart.coverTest T cover r
local notation "chart" => Scheme.toSpecΓ (cover.X r)
local notation "sourceData" => D.chartNativeData r

variable [IsAffine Y]

/-- All original primitive operations are read from the actual descended
vertex after restriction to the given affine test. -/
theorem affineTestModel_read (a : P.shape.Vertex) :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    SheafPolynomialModel.toChartNaturalModel (X := Y) (T := P.theory a) (rank := P.rank a) (P.degree a)
        (D.affineTestDescendedModel r f a) (D.affineTestFrame r f a) =
      (D.affineTestCandidate r f).model a := by
  letI := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let c := P.chartPointCandidateEquiv (D.point r)
  let A := Realization.model sourceData a
  let frame := Realization.frame sourceData a
  rw [D.affineTestModel_recovers]
  change SheafPolynomialModel.toChartNaturalModel (X := Y) (T := P.theory a) (rank := P.rank a) (P.degree a) (A.pullback (f ≫ chart))
      (canonicalPulledFrame (P.rank a) A.str.carrier frame (f ≫ chart)) =
    (c.mapCoefficients (affineTestCoefficientMap (T := T) (cover := cover) r f)).model a
  rw [SheafPolynomialModel.toChartNaturalModel_pullback, c.mapCoefficients_model,
    affineTestChartAppLE_eq (T := T) (cover := cover) r f,
    ← NaturalModel.baseChange_comp, ← SheafPolynomialModel.toSpecNaturalModel_eq_baseChange]
  let μ := affineTestCoefficientMap (T := T) (cover := cover) r f
  exact congrArg (fun M : NaturalModel Γ(cover.X r, ⊤) (P.theory a) (P.rank a) =>
    M.baseChange μ.toRingHom) (D.affineChartModel_read r a)

/-- Every rectangular generator's natural state family is read from the
actual descended generator on the given affine test, without using an
inverse of the generator. -/
theorem affineTestChange_read (h : P.shape.Edge) :
    letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
    (freeChartChangeEquiv (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      (D.affineTestDescendedModel r f h.1) (D.affineTestDescendedModel r f h.2.1)
      (D.affineTestFrame r f h.1) (D.affineTestFrame r f h.2.1)
      (P.interpretation h) (D.affineTestDescendedChange r f h)).val =
      ((D.affineTestCandidate r f).change h).val := by
  letI := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra (affineTestOver (T := T) (cover := cover) r f)
  let c := P.chartPointCandidateEquiv (D.point r)
  let A := Realization.model sourceData h.1
  let B := Realization.model sourceData h.2.1
  let fa := Realization.frame sourceData h.1
  let fb := Realization.frame sourceData h.2.1
  let H := Realization.edge sourceData h
  rw [D.affineTestChange_recovers]
  change (freeChartChangeEquiv (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      (A.pullback (f ≫ chart)) (B.pullback (f ≫ chart))
      (canonicalPulledFrame (P.rank h.1) A.str.carrier fa (f ≫ chart))
      (canonicalPulledFrame (P.rank h.2.1) B.str.carrier fb (f ≫ chart))
      (P.interpretation h) (H.pullback (f ≫ chart))).val =
    ((c.mapCoefficients (affineTestCoefficientMap (T := T) (cover := cover) r f)).change h).val
  rw [freeChartChangeEquiv_pullback_val, c.mapCoefficients_edge,
    affineTestChartAppLE_eq (T := T) (cover := cover) r f,
    ← NaturalLinearStateFamily.semanticBaseChange_comp]
  let R := Γ(cover.X r, ⊤)
  let μ := affineTestCoefficientMap (T := T) (cover := cover) r f
  let norm := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  let localFamily := (freeChartChangeEquiv (X := Spec (.of R)) (S := P.theory h.1) (T := P.theory h.2.1)
    (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
    A B fa fb (P.interpretation h) H).val
  have read : localFamily.semanticBaseChange norm = (c.change h).val :=
    (specFreeChartChangeEquiv_val (R := R) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      A B fa fb (P.interpretation h) H).symm.trans (D.affineChartGenerator_read r h)
  exact congrArg (fun K : NaturalLinearStateFamily R (P.interpretation h).onSort
    (P.rank h.1) (P.rank h.2.1) => K.semanticBaseChange μ.toRingHom) read

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
