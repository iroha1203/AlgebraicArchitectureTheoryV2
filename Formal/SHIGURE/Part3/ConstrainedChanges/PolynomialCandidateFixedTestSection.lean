import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedNameFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientSquareTest

/-! # The section matrix of a named fixed frame

## Implementation notes

Read the fixed pin and ambient frame in a single module so that
postcomposition with a common change of model cancels.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {R : Type u} [CommRing R] {p : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest p)

/-- The fixed identification on a chart of Definition 8.5 in the
ambient basis used for all coefficients of its vertex. -/
def testFixedSection :
    Matrix.GeneralLinearGroup (Fin (P.fixedRank b s)) Γ(Spec (.of R), ⊤) :=
  freeSheafAutomorphismMulEquiv _ _ (pullFreeFrame p (A.fixedNameFrame b s) ≪≫
    (rankFrame (P.fixedRanks b s) (t.frame (P.fixedVertex b) ((P.fixedNames b).val.onSort s))).symm)

/-- Theorem 8.6 reads exactly the original fixed GL, including its
inverse. The extra fixed source frame has been included in the pin. -/
theorem testFixedSection_eq :
    A.testFixedSection b s t =
      A.affineFixedSectionGL (OriginalAffineTest.toFramedAffineChart A t) b s := by
  unfold testFixedSection affineFixedSectionGL framedCarrierIsoEquiv
  apply congrArg (freeSheafAutomorphismMulEquiv (Spec (.of R)) (P.fixedRank b s))
  apply Iso.ext
  simp only [fixedNameFrame, pullFreeFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
