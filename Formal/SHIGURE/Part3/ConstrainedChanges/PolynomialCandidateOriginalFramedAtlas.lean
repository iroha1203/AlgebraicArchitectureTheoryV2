import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentSharedChartSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasReadback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeHomAtlas

/-! # Reading the independent diagram in the frames used for the extra locus

## Implementation notes

Theorem 8.6 uses the same frames for the polynomial equations and the
descent comparison. The simultaneous trivialization chosen from the ranks
alone need not realize prescribed coordinates. Here the tests can be any
family on the supplied cover, before testing even one extra equation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- The actual vertex transitions, mixed generators and retained sections
on the supplied cover, with the full local relations inherited from A. -/
def originalFramedAtlas : FramedNativeAtlas P (affineAtlasCover U) where
  native := A.actualHomAtlas (affineAtlasCover U)
  frame r := (tests r).frame
  param r := A.affineParameter (OriginalAffineTest.toFramedAffineChart A (tests r))
  relation := (A.actualHomAtlas_laws (affineAtlasCover U) law).relation

/-- The prescribed shared frames impose precisely the shared matrix
equations on every edge of the same actual diagram. -/
theorem originalFramedAtlas_shared (r : U.I₀) :
    (A.originalFramedAtlas law U tests).Shared r := by
  intro e
  let c := OriginalAffineTest.toFramedAffineChart A (tests r)
  exact specFramedShared_matrix (R := c.ring) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (A.affinePulledModel c e.1) (A.affinePulledModel c e.2.1) (c.frame e.1) (c.frame e.2.1)
    (P.interpretation e) (A.affinePulledEdge c e) (P.sharedSorts e) (P.sharedRanks e)
    (A.framedSharedGenerator_comm c e)

/-- Read the Law, mixed, shared and named relation residuals in one atlas. -/
def originalExplicitAtlas : ExplicitAffineAtlas P U :=
  (A.originalFramedAtlas law U tests).toExplicit (A.originalFramedAtlas_shared law U tests)

/-- No second family of coordinates is introduced for the extra locus. -/
theorem originalExplicitAtlas_data (r : U.I₀) :
    ((A.originalExplicitAtlas law U tests).core r).data = OriginalAffineTest.readout A (tests r) := by
  let D := A.originalFramedAtlas law U tests
  let h := A.originalFramedAtlas_shared law U tests
  have step : ((A.originalExplicitAtlas law U tests).core r).data = (D.localNatural r (h r)).readout := rfl
  refine step.trans ?_
  refine (PolynomialCandidateFullObject.naturalData_readout (R := U.X r) P
    (D.model r) (D.edge r) (D.frame r) (D.param r) (h r)).trans ?_
  rfl

/-- The decoded transitions and mixed generators recover the actual
pullback diagram, before descent and before taking the path quotient. -/
theorem originalExplicitAtlas_native :
    (A.originalExplicitAtlas law U tests).nativeDiagram = A.actualHomAtlas (affineAtlasCover U) :=
  (A.originalFramedAtlas law U tests).nativeDiagram_readback (A.originalFramedAtlas_shared law U tests)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
