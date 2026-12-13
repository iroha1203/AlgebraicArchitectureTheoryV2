import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFramedRealization

/-! # Read back the original mixed maps and parameter sections in given frames -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (C : ExplicitChartCore P R)
    (E : ∀ (v : P.shape.Vertex) (_ : (P.signature v).SortType), (Spec (.of R)).Modules)
    (F : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ E v s)

/-- Use the two given frames and the edge's sort map to recover carrier maps from natural linear
actions in Theorem 8.6. -/
private abbrev edgeEquiv (e : P.shape.Edge) :=
  specFreeChartCarrierNaturalsEquiv (R := R) (sig := P.signature e.1) (tau := P.signature e.2.1)
    (P.rank e.1) (P.rank e.2.1) (E e.1) (E e.2.1) (F e.1) (F e.2.1) (P.interpretation e).onSort

/-- Readback of the full original rectangular coordinates identifies
the original carrier maps, without assuming invertibility. -/
theorem edgeOn_recovers_carriers (D : NaturalDiagramData P R) (same : C.naturalData = D)
    (e : P.shape.Edge) (H : ∀ s, E e.1 s ⟶ E e.2.1 ((P.interpretation e).onSort s))
    (read : (D.edge e).val = edgeEquiv E F e H) :
    (C.edgeOn E F e).onSort = H := by
  apply (edgeEquiv E F e).injective
  exact (C.edgeOn_readout E F e).trans
    ((congrArg (fun N : NaturalDiagramData P R => (N.edge e).val) same).trans read)

/-- Use the rank-one source and the declared target frame to recover the parameter map from its
column in Theorem 8.6. -/
private abbrev parameterEquiv (p : P.Parameter) :=
  freeChartLinearMapMatrixEquiv (m := 1) (Iso.refl (Marked.freeModuleSheaf (Spec (.of R)) 1))
    (F (P.parameterVertex p) (P.parameterSort p))

/-- The original scalar entries determine the whole parameter section
from a rank-one free module, through the canonical Gamma-Spec map. -/
theorem parameterOn_recovers_section (p : P.Parameter)
    (H : Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ E (P.parameterVertex p) (P.parameterSort p))
    (read : ∀ i, C.data.parameters p i =
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv (parameterEquiv E F p H i 0)) :
    C.parameterOn E F p = H := by
  let G := parameterEquiv E F p
  let γ := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  apply G.injective
  change G (G.symm (fun i _ => γ.symm (C.data.parameters p i))) = G H
  rw [G.apply_symm_apply]
  ext i j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  rw [read i, γ.symm_apply_apply]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore
