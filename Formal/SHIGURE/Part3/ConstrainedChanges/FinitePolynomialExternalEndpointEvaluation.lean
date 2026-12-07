import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointCoefficient
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Polynomial values of labelled endpoint matrix probes

A basis vector and an output coordinate read one entry of the actual
prescribed-rank state map. Forward and inverse entries are taken from the
same native isomorphism. Retained entries and coefficient specialization
therefore induce a polynomial evaluation identity.
-/

universe u u₁ u₂ u₃ u₄

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams

section PointEquiv

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) {D E : IndexedSemanticDiagram P (R := R)} (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (K : Type u) [CommRing K] [Algebra R K]

/-- The original prescribed-rank charts of a native endpoint identification
give an equivalence, with the native inverse as its inverse. -/
def externalEndpointPointEquiv :
    (Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) ≃
      (Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) :=
  (originalPointEquiv (P D.1) Q (same D.1) K D.2 v).trans
    ((((PolynomialIndexedPoints.functor K).mapIso α).toEquiv).trans
      (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm)

/-- The forward function is the existing original endpoint point readout. -/
theorem externalEndpointPointEquiv_apply
    (p : Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) :
    externalEndpointPointEquiv P Q same v α K p =
      externalEndpointPointReadout P Q same v α K p := rfl

/-- The inverse function reads the inverse of the same native identification. -/
theorem externalEndpointPointEquiv_symm_apply
    (p : Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) :
    (externalEndpointPointEquiv P Q same v α K).symm p =
      externalEndpointPointReadout P Q same v α.symm K p := rfl

end PointEquiv

/-- Matrix probes consist of a labelled basis vector and a function reading
the desired output coordinate. Read both directions of the same equivalence. -/
def endpointProbeValues {X : Type u₁} {Y : Type u₂} {K : Type u}
    {σ : Type u₃} {τ : Type u₄} (α : X ≃ Y)
    (forward : σ → X × (Y → K)) (reverse : τ → Y × (X → K)) : σ ⊕ τ → K
  | .inl i => (forward i).2 (α (forward i).1)
  | .inr j => (reverse j).2 (α.symm (reverse j).1)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
