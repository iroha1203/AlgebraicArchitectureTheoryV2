import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartDescentExamples
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-! # The original quadratic chart on D(2) and D(3)

The original chart point restricts to the existing fppf cover. Both actual
coefficient maps to any geometric double overlap give the same original
candidate there.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples

/-- The existing integral base test of the D(2), D(3) cover. -/
abbrev integralTest := PolynomialEvaluationChart.CandidateChartDescentExamples.originalTest

/-- Use the map from each original affine cover member to the integral test. -/
private abbrev memberTest (r : localCover.I₀) :=
  PolynomialEvaluationChart.coverTest integralTest localCover r

/-- Read the coefficient algebra as sections of the chosen member. -/
private abbrev MemberRing (r : localCover.I₀) : Type := Γ(localCover.X r, ⊤)

/-- The original test scheme of a geometric double overlap. -/
abbrev overlapTest (r s : localCover.I₀) := pairTest integralTest localCover r s

/-- Global sections of the original geometric double overlap. -/
abbrev OverlapSections (r s : localCover.I₀) : Type := Γ((overlapTest r s).left, ⊤)

/-- Read the complete candidate from the original quadratic coordinate point. -/
private abbrev originalCandidate := quadraticSpec.chartPointCandidateEquiv quadraticChartPoint

/-- The same original quadratic point, over each member's actual section algebra. -/
def originalCoverPoint (r : localCover.I₀) :
    letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
    quadraticSpec.chart.Point (R := MemberRing r) := by
  letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
  exact quadraticSpec.chartPointCandidateEquiv.symm
    (originalCandidate.mapCoefficients (Algebra.ofId ℤ (MemberRing r)))

/-- The cover point reads exactly the restriction of the original candidate. -/
theorem originalCoverPoint_candidate (r : localCover.I₀) :
    letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
    quadraticSpec.chartPointCandidateEquiv (originalCoverPoint r) =
      originalCandidate.mapCoefficients (Algebra.ofId ℤ (MemberRing r)) := by
  letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
  exact quadraticSpec.chartPointCandidateEquiv.apply_symm_apply _

/-- Read the coefficient map of the left geometric projection via the affine member chart. -/
private def leftCoefficients (r s : localCover.I₀) :
    letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    MemberRing r →ₐ[ℤ] OverlapSections r s := by
  letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact SHIGURE.specOverPointEquiv (overlapTest r s) (MemberRing r)
    (pairLeft integralTest localCover r s ≫ affineTest (memberTest r))

/-- Read the coefficient map of the right geometric projection via the affine member chart. -/
private def rightCoefficients (r s : localCover.I₀) :
    letI : Algebra ℤ (MemberRing s) := SHIGURE.globalSectionsAlgebra (memberTest s)
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    MemberRing s →ₐ[ℤ] OverlapSections r s := by
  letI : Algebra ℤ (MemberRing s) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact SHIGURE.specOverPointEquiv (overlapTest r s) (MemberRing s)
    (pairRight integralTest localCover r s ≫ affineTest (memberTest s))

/-- Direct restriction agrees with restriction through a cover member for the entire original candidate. -/
private theorem restrictOriginalCandidate {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (f : R →ₐ[ℤ] S) :
    (originalCandidate.mapCoefficients (Algebra.ofId ℤ R)).mapCoefficients f =
      originalCandidate.mapCoefficients (Algebra.ofId ℤ S) := by
  have composition : f.comp (Algebra.ofId ℤ R) = Algebra.ofId ℤ S :=
    AlgHom.ext (fun z => f.commutes z)
  exact (originalCandidate.mapCoefficients_comp (Algebra.ofId ℤ R) f).trans
    (congrArg (fun g : ℤ →ₐ[ℤ] S => originalCandidate.mapCoefficients g) composition)

/-- The original point from the left chart, read over the double overlap. -/
def leftCandidate (r s : localCover.I₀) :
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    CandidateDiagram quadraticSpec (OverlapSections r s) := by
  letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact (quadraticSpec.chartPointCandidateEquiv (originalCoverPoint r)).mapCoefficients
    (leftCoefficients r s)

/-- The original point from the right chart, read over the double overlap. -/
def rightCandidate (r s : localCover.I₀) :
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    CandidateDiagram quadraticSpec (OverlapSections r s) := by
  letI : Algebra ℤ (MemberRing s) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact (quadraticSpec.chartPointCandidateEquiv (originalCoverPoint s)).mapCoefficients
    (rightCoefficients r s)

/-- Both readings return the same whole coefficient candidate, including its inverses. -/
theorem overlapCandidates_agree (r s : localCover.I₀) :
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    leftCandidate r s = rightCandidate r s := by
  letI : Algebra ℤ (MemberRing r) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra ℤ (MemberRing s) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  have left := congrArg (fun c : CandidateDiagram quadraticSpec (MemberRing r) =>
    c.mapCoefficients (leftCoefficients r s)) (originalCoverPoint_candidate r)
  have right := congrArg (fun c : CandidateDiagram quadraticSpec (MemberRing s) =>
    c.mapCoefficients (rightCoefficients r s)) (originalCoverPoint_candidate s)
  exact (left.trans (restrictOriginalCandidate (leftCoefficients r s))).trans
    (right.trans (restrictOriginalCandidate (rightCoefficients r s))).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
