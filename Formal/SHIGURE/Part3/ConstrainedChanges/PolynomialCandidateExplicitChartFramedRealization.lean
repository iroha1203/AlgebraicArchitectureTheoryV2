import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartCore

/-! # Realize the original lawful arrays in any chosen carrier frames -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (C : ExplicitChartCore P R)
    (E : ∀ (v : P.shape.Vertex) (_ : (P.signature v).SortType), (Spec (.of R)).Modules)
    (frame : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ E v s)

/-- Realize the actual independent lawful operations in the given carrier
frames, without changing the original free carriers or their ranks. -/
noncomputable def modelOn (v : P.shape.Vertex) : SheafPolynomialModel (Spec (.of R))
    (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  NaturalModel.toSpecSheafOnCarriers (R := R) (sig := P.signature v)
    (P.rank v) (P.equation v) (C.naturalData.models v) (P.degree v) (C.naturalData.bounds v) (E v) (frame v)

/-- Decode the original rectangular matrix with its primitive preservation,
using the same independently constructed carrier models. -/
noncomputable def edgeOn (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (C.modelOn E frame e.1) (C.modelOn E frame e.2.1) :=
  (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := P.signature e.1) (sig₁ := P.signature e.2.1)
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1) (P.degree e.2.1) (C.naturalData.models e.1) (C.naturalData.models e.2.1)
    (C.naturalData.bounds e.1) (C.naturalData.bounds e.2.1) (E e.1) (E e.2.1)
    (frame e.1) (frame e.2.1) (P.interpretation e)).symm (C.naturalData.edge e)

/-- Both directions use the same full rectangular generator family. -/
theorem edgeOn_readout (e : P.shape.Edge) :
    specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
      (E e.1) (E e.2.1) (frame e.1) (frame e.2.1)
      (P.interpretation e).onSort (C.edgeOn E frame e).onSort = (C.naturalData.edge e).val := by
  let G := specFreeChartCarrierNaturalsEquiv (R := R) (sig := P.signature e.1) (tau := P.signature e.2.1)
    (P.rank e.1) (P.rank e.2.1) (E e.1) (E e.2.1) (frame e.1) (frame e.2.1) (P.interpretation e).onSort
  have raw := specFreeChartReconstructedChangeEquiv_symm_onSort (R := R)
    (sig₀ := P.signature e.1) (sig₁ := P.signature e.2.1)
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1) (P.degree e.2.1) (C.naturalData.models e.1) (C.naturalData.models e.2.1)
    (C.naturalData.bounds e.1) (C.naturalData.bounds e.2.1) (E e.1) (E e.2.1)
    (frame e.1) (frame e.2.1) (P.interpretation e) (C.naturalData.edge e)
  change (C.edgeOn E frame e).onSort = G.symm (C.naturalData.edge e).val at raw
  exact (congrArg G raw).trans (G.apply_symm_apply _)

/-- Recover the retained parameter as the original rank-one sheaf map
into this same vertex carrier. -/
noncomputable def parameterOn (p : P.Parameter) :
    Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ E (P.parameterVertex p) (P.parameterSort p) :=
  (freeChartLinearMapMatrixEquiv (Iso.refl _)
    (frame (P.parameterVertex p) (P.parameterSort p))).symm
      (fun i _ => (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm (C.data.parameters p i))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore
