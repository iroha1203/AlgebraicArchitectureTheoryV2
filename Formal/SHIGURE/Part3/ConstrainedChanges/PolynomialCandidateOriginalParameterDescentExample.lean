import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # The retained parameter on the original D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

/-- Fix the quadratic two-chart datum for testing recovery and overlap compatibility of the Theorem
8.6 parameter. -/
private abbrev D := originalPairwise
/-- Select D(2) to test whether a zero global map can recover the Definition 8.5 parameter. -/
private abbrev two : localCover.I₀ := (0 : Fin 2)
/-- Use the unique retained name in the quadratic Definition 8.5 specification to index local maps.
-/
private abbrev p : quadraticSpec.Parameter := ()
/-- Locate the descended carrier at the vertex prescribed by the quadratic Definition 8.5 parameter.
-/
private abbrev vertex := quadraticSpec.parameterVertex p
/-- Select the parameter's declared sort for reading its rank-one frame in the Definition 8.5
example. -/
private abbrev sort := quadraticSpec.parameterSort p

/-- Use coefficient transport of the quadratic candidate to recover one on either chart in the
Theorem 8.6 example. -/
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

/-- Read a global map in the local free line and vertex counit to test Theorem 8.6 parameter
recovery. -/
private noncomputable abbrev restrictParameter (r : localCover.I₀)
    (H : RealizationFamilies.Marked.freeModuleSheaf integralTest.left 1 ⟶
      D.descendedParameterCarrier p) :
    RealizationFamilies.Marked.freeModuleSheaf (localCover.X r) 1 ⟶
      (D.model r vertex).str.carrier sort :=
  (freeModuleSheafPullbackIso (localCover.f r) 1).inv ≫
    (Scheme.Modules.pullback (localCover.f r)).map H ≫ (D.parameterVertexCounit p r).hom

/-- Extract the sole entry in the given quadratic carrier frame to distinguish Theorem 8.6 parameter
maps. -/
private noncomputable abbrev chartEntry (r : localCover.I₀)
    (H : RealizationFamilies.Marked.freeModuleSheaf (localCover.X r) 1 ⟶
      (D.model r vertex).str.carrier sort) : Γ(localCover.X r, ⊤) :=
  freeSheafLinearMapMatrixEquiv (localCover.X r) 1 1 (H ≫ (D.frame r vertex sort).inv)
    (0 : Fin 1) (0 : Fin 1)

/-- Combine the frame formula with the chart value one to test Theorem 8.6 recovery on each member.
-/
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

/-- Read the zero map on the free generator to rule it out as the recovered quadratic parameter in
Theorem 8.6. -/
private theorem freeMatrix_zero_entry (X : Scheme) :
    freeSheafLinearMapMatrixEquiv X 1 1 0 (0 : Fin 1) (0 : Fin 1) = 0 := by
  rw [freeSheafLinearMapMatrix_namedGenerator]
  change freeModuleSheafSectionsEquiv X ⊤ 1 0 (0 : Fin 1) = 0
  exact congrFun (map_zero (freeModuleSheafSectionsEquiv X ⊤ 1)) (0 : Fin 1)

/-- Read D(2) sections through D(6) in the rationals to separate zero and one in the Theorem 8.6
example. -/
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

/-- The actual original quadratic parameter satisfies the full overlap
condition of Proposition 7.9 in the original carrier datum. -/
theorem originalQuadraticParameter_compatible :
    ParameterDatumCompatible localCover (D.originalParameterCarrierDatum p) (D.parameter p) :=
  fun {_} q {_ _} a b ha hb => D.parameterTestSquare p q a b ha hb

/-- Use D(3) as the unchanged member when testing the Proposition 7.9 overlap condition. -/
private abbrev three : localCover.I₀ := (1 : Fin 2)

/-- Replace only the D(2) parameter by zero to test the need for Proposition 7.9 overlap
compatibility. -/
private noncomputable def parameterDatumWithoutTwo (r : localCover.I₀) :
    RealizationFamilies.Marked.freeModuleSheaf (localCover.X r) 1 ⟶
      ((D.originalParameterCarrierDatum p).obj r).obj :=
  if (show Fin 2 from r) = 0 then 0 else D.parameter p r

/-- Reduce the D(2) side of the Proposition 7.9 test square to zero for the modified parameter
family. -/
private theorem parameterDatumWithoutTwo_atTwo : parameterDatumWithoutTwo two = 0 := by
  simp only [parameterDatumWithoutTwo, if_true]

/-- Recover the unchanged D(3) map on the other side of the modified Proposition 7.9 test square. -/
private theorem parameterDatumWithoutTwo_atThree :
    parameterDatumWithoutTwo three = D.parameter p three := by
  simp only [parameterDatumWithoutTwo, if_neg (by decide : (1 : Fin 2) ≠ 0)]

/-- Compare the two pulled free lines on D(6) to cancel the source isomorphism in the Proposition
7.9 test. -/
private abbrev overlapSourceFrame :=
  freeModuleSheafPullbackIso overlapToTwo 1 ≪≫ (freeModuleSheafPullbackIso overlapToThree 1).symm

/-- If the modified family satisfies Proposition 7.9 compatibility, its zero D(2) entry forces the
D(3) map to vanish on D(6). -/
private theorem pullbackAtThree_zero_of_compatible
    (compatible : ParameterDatumCompatible localCover (D.originalParameterCarrierDatum p)
      parameterDatumWithoutTwo) :
    (Scheme.Modules.pullback overlapToThree).map (D.parameter p three) = 0 := by
  have square := compatible overlapMap (r := two) (l := three) overlapToTwo overlapToThree
    overlapToTwo_triangle overlapToThree_triangle
  have read : 0 = overlapSourceFrame.hom ≫
      (Scheme.Modules.pullback overlapToThree).map (D.parameter p three) := by
    simpa only [parameterDatumWithoutTwo_atTwo, parameterDatumWithoutTwo_atThree,
      Functor.map_zero, zero_comp] using square
  apply (cancel_epi overlapSourceFrame.hom).1
  simpa only [comp_zero] using read.symm

/-- Replacing the actual D(2) parameter by zero while keeping the original
D(3) value breaks the overlap condition on their actual D(6) test. -/
theorem originalQuadraticParameterWithoutTwo_not_compatible :
    ¬ ParameterDatumCompatible localCover (D.originalParameterCarrierDatum p) parameterDatumWithoutTwo := by
  intro compatible
  let F := Scheme.Modules.pullback overlapToThree
  let target := canonicalPulledFrame (quadraticSpec.rank vertex) (D.model three vertex).str.carrier
    (D.frame three vertex) overlapToThree sort
  let H := (freeModuleSheafPullbackIso overlapToThree 1).inv ≫ F.map (D.parameter p three) ≫ target.inv
  let entry := fun h => freeSheafLinearMapMatrixEquiv overlapScheme 1 1 h (0 : Fin 1) (0 : Fin 1)
  have hzero : H = 0 := by
    have localZero : F.map (D.parameter p three) = 0 := pullbackAtThree_zero_of_compatible compatible
    simp only [H, localZero, zero_comp, comp_zero]
  have zeroEntry : entry H = 0 :=
    (congrArg entry hzero).trans (freeMatrix_zero_entry overlapScheme)
  have oneEntry : entry H = 1 := by
    have read := congrArg (fun A : Matrix (Fin 1) (Fin 1) Γ(overlapScheme, ⊤) => A 0 0)
      (D.parameter_pullback_matrix p three overlapToThree)
    exact read.trans
      ((congrArg (fun x => overlapToThree.appTop.hom x) (memberParameter_one three)).trans (map_one _))
  have conflict : (0 : Γ(overlapScheme, ⊤)) = 1 := zeroEntry.symm.trans oneEntry
  exact zero_ne_one conflict

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
