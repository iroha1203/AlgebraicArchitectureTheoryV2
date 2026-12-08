import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentCommonOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedIdentificationCharts

/-!
# Full preserving fixed-identification GLs on actual chart overlaps

## Implementation notes

Keep each fixed mark as an actual pullback of its original whole isomorphism. The overlap
comparison therefore relates both arrows and preserves the primitive operations. A comparison of
only the ranks would not recover the marked maps.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {Y : Scheme.{u}} {q : Y ⟶ T.left}

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Pull back the original named fixed source frame to the common test. -/
noncomputable def fixedSourceFrameOn (q : Y ⟶ T.left) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :=
  pullFreeFrame q (originalFixedFrame (P := P) (T := T) f s)

/-- At a fixed sort, the ambient frame uses its prescribed rank equality. -/
noncomputable def fixedTargetFrameOn (a : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :=
  rankFrame (P.fixedRanks f s) (A.chartFrameOn a (P.fixedVertex f) ((P.fixedNames f).val.onSort s))

/-- Read the original named fixed mark on the common test in the given
chart leg's actual ambient coordinates. -/
noncomputable def chartFixedGLOn (a : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    Matrix.GeneralLinearGroup (Fin (P.fixedRank f s)) Γ(Y, ⊤) :=
  framedCarrierIsoEquiv (fixedSourceFrameOn q f s) (A.fixedTargetFrameOn a f s)
    (((A.fixedMark f).pullback q).onSort s)

/-- The same ambient transition, with the index type of the named fixed sort. -/
noncomputable def chartFixedTargetGLOn (a b : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    Matrix.GeneralLinearGroup (Fin (P.fixedRank f s)) Γ(Y, ⊤) :=
  framedCarrierIsoEquiv (A.fixedTargetFrameOn a f s) (A.fixedTargetFrameOn b f s) (Iso.refl _)

/-- The classified GL recovers both arrows of the originally given fixed
identification. All primitive preservation is that of this same mark. -/
theorem chartFixedGLOn_recovers (a : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    frameGL (fixedSourceFrameOn q f s) (A.fixedTargetFrameOn a f s) (A.chartFixedGLOn a f s) =
      ((A.fixedMark f).pullback q).onSort s :=
  (framedCarrierIsoEquiv _ _).symm_apply_apply _

/-- The original fixed forward matrices satisfy the transport square along
every compatible overlap test. -/
theorem chartFixedGLOn_transport (a b : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    A.chartFixedTargetGLOn a b f s * A.chartFixedGLOn a f s = A.chartFixedGLOn b f s := by
  unfold chartFixedTargetGLOn chartFixedGLOn
  rw [framedCarrierIsoEquiv_comp, Iso.trans_refl]

/-- Transport acts on the fixed inverse matrices in the reverse order. -/
theorem chartFixedGLOn_inverse_transport (a b : A.AffineChartLeg q) (f : P.FixedBlock)
    (s : (P.fixedSignature f).SortType) :
    (A.chartFixedGLOn b f s)⁻¹ * A.chartFixedTargetGLOn a b f s = (A.chartFixedGLOn a f s)⁻¹ := by
  apply mul_right_cancel (b := A.chartFixedGLOn a f s)
  rw [mul_assoc, A.chartFixedGLOn_transport a b f s, inv_mul_cancel, inv_mul_cancel]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
