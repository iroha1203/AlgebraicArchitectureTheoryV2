import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData

/-! # The original overlap comparison on the extra polynomial conditions

The double-overlap chart is computed from the source chart and the same
GL used by the actual geometric descent isomorphism. The target's inverse
is the inverse of the newly read value.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open PolynomialRealizations SemanticChanges.CompletionCandidates MvPolynomial

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

local notation "memberTest" => PolynomialEvaluationChart.coverTest T cover
local notation "overlapTest" => pairTest T cover

/-- The original left candidate on the actual double overlap. -/
def overlapSourceCandidate (r s : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
      SHIGURE.globalSectionsAlgebra (overlapTest r s)
    CandidateDiagram P Γ((overlapTest r s).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact (P.chartPointCandidateEquiv (D.point r)).mapCoefficients
    (SHIGURE.specOverPointEquiv (overlapTest r s) (↥(Γ(cover.X r, ⊤) : CommRingCat.{u}))
      (pairLeft T cover r s ≫ affineTest (memberTest r)))

/-- The original destination candidate on the actual double overlap. -/
def overlapTargetCandidate (r s : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
      SHIGURE.globalSectionsAlgebra (overlapTest r s)
    CandidateDiagram P Γ((overlapTest r s).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra k Γ(cover.X s, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact (P.chartPointCandidateEquiv (D.point s)).mapCoefficients
    (SHIGURE.specOverPointEquiv (overlapTest r s) (↥(Γ(cover.X s, ⊤) : CommRingCat.{u}))
      (pairRight T cover r s ≫ affineTest (memberTest s)))

/-- The original GL computes the new raw array and its extra vanishing and
unit inverse on the actual double overlap, retaining the given candidate
inverse on the destination. -/
theorem overlapExtraRecovers (r s : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
      SHIGURE.globalSectionsAlgebra (overlapTest r s)
    letI := SHIGURE.globalSectionsAlgebra (memberTest r)
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
    letI := SHIGURE.globalSectionsAlgebra (memberTest s)
    letI : Algebra k Γ(cover.X s, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest s)
    let x := (D.overlapSourceCandidate r s).data.changeChart (D.comparison r s).matrices
    (∀ i, aeval x.coordinates (P.extraEquation i) = 0) ∧
      (∀ j, (D.overlapTargetCandidate r s).unitInverse j *
        aeval x.coordinates (P.unitValue j) = 1) := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r s)
  letI := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra k Γ(cover.X s, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest s)
  let a : WholeDiagramMatrixComparison (D.overlapSourceCandidate r s).toSemantic
      (D.overlapTargetCandidate r s).toSemantic := D.comparison r s
  exact ⟨a.changeChart_extra_eq_zero, a.changeChart_unitEquation⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
