import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverCoefficients

/-! # Identity GL for the original quadratic overlap points -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples

/-- The exact type of a GL comparison of the original two points on their
    geometric fiber product. -/
abbrev OriginalOverlapComparison (r s : localCover.I₀) : Type :=
  OriginalCoverComparison quadraticSpec integralTest localCover originalCoverPoint r s

/-- Transport the original identity comparison along equality of the whole
    coefficient candidate and retain its entire identity basis family. -/
private def identityComparisonOfCandidateEq {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P : PolynomialDiagramSpec k} {x y : CandidateDiagram P R} (h : x = y) :
    {c : WholeDiagramMatrixComparison x.toSemantic y.toSemantic // ∀ v, c.matrices v = 1} := by
  cases h
  exact ⟨WholeDiagramMatrixComparison.refl x.toSemantic,
    fun v => congrFun (WholeDiagramMatrixComparison.refl_matrices x.toSemantic) v⟩

/-- Choose the identity comparison after identifying the two actual restricted candidates. -/
private def originalOverlapIdentity (r s : localCover.I₀) :
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    {c : OriginalOverlapComparison r s // ∀ v, c.matrices v = 1} := by
  letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact identityComparisonOfCandidateEq (P := quadraticSpec)
    (x := leftCandidate r s) (y := rightCandidate r s) (overlapCandidates_agree r s)

/-- Every actual double overlap carries the original identity GL comparison. -/
def originalOverlapComparison (r s : localCover.I₀) : OriginalOverlapComparison r s :=
  (originalOverlapIdentity r s).val

/-- The comparison includes the entire identity matrix family on the overlap. -/
theorem originalOverlapComparison_matrices (r s : localCover.I₀)
    (v : quadraticSpec.shape.Vertex) :
    letI : Algebra ℤ (OverlapSections r s) := SHIGURE.globalSectionsAlgebra (overlapTest r s)
    (originalOverlapComparison r s).matrices v = 1 :=
  (originalOverlapIdentity r s).property v

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
