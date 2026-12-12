import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedTestMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRecordedTests

/-! # Reading the fixed endpoint through the descent counit

## Implementation notes

Apply the same counit to the chosen chart frame and to the fixed
identification. The common comparison cancels before normalization.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open IndependentMarkedDiagram PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (C : MarkedAffineCandidate P T) (r : C.U.I₀)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The target counit in Theorem 8.6 cancels in a fixed GL
even when the vertex rank uses the equality of Definition 8.5. -/
private theorem cancelCounit {X : Scheme.{u}} {m n : ℕ} {M N W : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (x : Marked.freeModuleSheaf X n ≅ W)
    (e : n = m) (z : N ≅ W) (v : M ≅ N) (u : M ≅ W) (h : v ≪≫ z = u) :
    framedCarrierIsoEquiv a (rankFrame e (x ≪≫ z.symm)) v =
      framedCarrierIsoEquiv a (rankFrame e x) u := by
  rw [← framedCarrierIsoEquiv_postcomp a _ z v, h]
  have hx : rankFrame e (x ≪≫ z.symm) ≪≫ z = rankFrame e x := by
    simp only [rankFrame, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hx]

/-- The matrix extracted on the counit test of Theorem 8.6 is the
original array at this fixed name and sort of Definition 8.5. -/
theorem recordedTests_fixedSection :
    C.evaluate.val.testFixedSection b s (C.recordedTests r) =
      framedCarrierIsoEquiv (fixedSourceFrameOn (P := P) (T := T) (C.U.f r) b s)
        (rankFrame (P.fixedRanks b s) (C.D.frame r (P.fixedVertex b) ((P.fixedNames b).val.onSort s)))
        (((C.D.fixedIdentificationEquiv T r b).symm (C.arrays r b)).onSort s) := by
  rw [testFixedSection_eq]
  let marks := fun i c => (C.D.fixedIdentificationEquiv T i c).symm (C.arrays i c)
  have recover := C.D.toFramedNative.gluedFixed_recovers (T := T) (U := C.U)
    marks b (C.fixed b) r s
  exact cancelCounit (fixedSourceFrameOn (P := P) (T := T) (C.U.f r) b s)
    (C.D.frame r (P.fixedVertex b) ((P.fixedNames b).val.onSort s))
    (P.fixedRanks b s) _ _ _ recover

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
