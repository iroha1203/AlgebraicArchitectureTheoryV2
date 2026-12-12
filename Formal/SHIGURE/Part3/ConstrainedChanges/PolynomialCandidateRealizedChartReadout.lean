import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasReadback

/-! # Extracting the original arrays after realization in arbitrary frames

## Implementation notes

Step 3 of Theorem 8.6 requires the converse to reconstruction of
the independent diagram. Test the actual sheaf operations and carrier
maps in the prescribed frames. The parameter extraction uses the same
normalization from global sections of the spectrum.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {R : Type u} [CommRing R] (C : ExplicitChartCore P R)
    (E : ∀ (v : P.shape.Vertex) (_ : (P.signature v).SortType), (Spec (.of R)).Modules)
    (F : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ E v s)

/-- Reading each realized primitive, mixed map and retained parameter
gives precisely the original finite array in its coefficient ring. -/
theorem realized_rawData :
    PolynomialCandidateFullObject.rawData P (C.modelOn E F) (C.edgeOn E F) F
      (C.parameterOn E F) = C.data := by
  refine Eq.trans ?_ C.naturalData_readout
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    apply congrArg (boundedPrimitivePolynomialEquiv (P.degree v)).symm
    apply Subtype.ext
    have model := NaturalModel.specFreeChart_roundtrip (R := R)
      (sig := P.signature v) (P.rank v) (P.equation v) (C.naturalData.models v) (P.degree v)
      (C.naturalData.bounds v) (E v) (F v)
    exact congrArg (fun M : NaturalModel R (P.theory v) (P.rank v) => M.val) model
  · funext e
    have read := specFreeChartChangeEquiv_carriers (R := R) (S := P.theory e.1) (T := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
      (C.modelOn E F e.1) (C.modelOn E F e.2.1) (F e.1) (F e.2.1)
      (P.interpretation e) (C.edgeOn E F e)
    exact congrArg NaturalLinearStateFamily.matrices (read.trans (C.edgeOn_readout E F e))
  · funext p i
    let G := freeChartLinearMapMatrixEquiv (Iso.refl (Marked.freeModuleSheaf (Spec (.of R)) 1))
      (F (P.parameterVertex p) (P.parameterSort p))
    let γ := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    change γ (G (G.symm (fun j _ => γ.symm (C.data.parameters p j))) i 0) = C.data.parameters p i
    rw [G.apply_symm_apply, γ.apply_symm_apply]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore
