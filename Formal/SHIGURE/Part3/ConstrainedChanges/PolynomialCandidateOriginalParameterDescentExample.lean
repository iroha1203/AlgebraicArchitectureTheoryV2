import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # The retained parameter on the original D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

private abbrev D := originalPairwise
private abbrev two : localCover.I₀ := (0 : Fin 2)
private abbrev p : quadraticSpec.Parameter := ()
private abbrev vertex := quadraticSpec.parameterVertex p
private abbrev sort := quadraticSpec.parameterSort p

private theorem memberParameter_one (r : localCover.I₀) :
    (D.chartNativeData r).parameters p (0 : Fin 1) = 1 := by
  letI : Algebra ℤ Γ(localCover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest integralTest localCover r)
  change (quadraticSpec.chartPointCandidateEquiv (originalCoverPoint r)).data.parameters () (0 : Fin 1) = 1
  rw [originalCoverPoint_candidate r]
  change algebraMap ℤ Γ(localCover.X r, ⊤)
    ((quadraticSpec.chartPointCandidateEquiv quadraticChartPoint).data.parameters () (0 : Fin 1)) = 1
  rw [chartPoint_recovers_candidate]
  change algebraMap ℤ Γ(localCover.X r, ⊤) 1 = 1
  exact map_one _

private noncomputable abbrev restrictParameter (r : localCover.I₀)
    (H : RealizationFamilies.Marked.freeModuleSheaf integralTest.left 1 ⟶
      D.descendedParameterCarrier p) :
    RealizationFamilies.Marked.freeModuleSheaf (localCover.X r) 1 ⟶
      (D.model r vertex).str.carrier sort :=
  (freeModuleSheafPullbackIso (localCover.f r) 1).inv ≫
    (Scheme.Modules.pullback (localCover.f r)).map H ≫ (D.parameterVertexCounit p r).hom

private noncomputable abbrev chartEntry (r : localCover.I₀)
    (H : RealizationFamilies.Marked.freeModuleSheaf (localCover.X r) 1 ⟶
      (D.model r vertex).str.carrier sort) : Γ(localCover.X r, ⊤) :=
  freeSheafLinearMapMatrixEquiv (localCover.X r) 1 1 (H ≫ (D.frame r vertex sort).inv)
    (0 : Fin 1) (0 : Fin 1)

private theorem localParameter_entry (r : localCover.I₀) :
    chartEntry r (D.parameter p r) = 1 := by
  have entry := congrArg
    (fun A : Matrix (Fin 1) (Fin 1) Γ(localCover.X r, ⊤) => A 0 0)
    (D.parameter_framed_matrix p r)
  exact entry.trans (memberParameter_one r)

/-- Recover the original local parameter map through the actual descended
vertex counit. Its coordinate in each original frame is one. -/
theorem originalQuadraticDescendedParameter_recovers (r : localCover.I₀) :
    restrictParameter r (D.originalDescendedParameter p) = D.parameter p r ∧
      chartEntry r (restrictParameter r (D.originalDescendedParameter p)) = 1 := by
  have read : restrictParameter r (D.originalDescendedParameter p) = D.parameter p r :=
    D.originalDescendedParameter_recovers p r
  exact ⟨read, (congrArg (chartEntry r) read).trans (localParameter_entry r)⟩

private theorem freeMatrix_zero_entry (X : Scheme) :
    freeSheafLinearMapMatrixEquiv X 1 1 0 (0 : Fin 1) (0 : Fin 1) = 0 := by
  rw [freeSheafLinearMapMatrix_namedGenerator]
  change freeModuleSheafSectionsEquiv X ⊤ 1 0 (0 : Fin 1) = 0
  exact congrFun (map_zero (freeModuleSheafSectionsEquiv X ⊤ 1)) (0 : Fin 1)

private noncomputable def twoRational : Γ(localCover.X two, ⊤) →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp overlapToTwo.appTop.hom)

/-- The zero global map cannot recover even the D(2) member of the same
parameter datum. Its frame coordinate is distinguished from one by the
original D(6) rational test. -/
theorem originalQuadraticZeroParameter_rejected :
    restrictParameter two 0 ≠ D.parameter p two := by
  intro alleged
  have zeroMap : restrictParameter two 0 = 0 := by
    simp only [restrictParameter, Functor.map_zero, zero_comp, comp_zero]
  have zeroEntry : chartEntry two (restrictParameter two 0) = 0 := by
    calc
      _ = chartEntry two 0 := congrArg (chartEntry two) zeroMap
      _ = 0 := by
        change freeSheafLinearMapMatrixEquiv (localCover.X two) 1 1
          (0 ≫ (D.frame two vertex sort).inv) (0 : Fin 1) (0 : Fin 1) = 0
        rw [zero_comp]
        exact freeMatrix_zero_entry (localCover.X two)
  have distinct : (0 : Γ(localCover.X two, ⊤)) = 1 :=
    zeroEntry.symm.trans ((congrArg (chartEntry two) alleged).trans (localParameter_entry two))
  have image : (0 : ℚ) = 1 := by
    simpa only [map_zero, map_one] using congrArg twoRational distinct
  exact (zero_ne_one : (0 : ℚ) ≠ 1) image

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
