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

/-- An actual commuting state map on retained vectors also commutes in the
inverse direction, since both state maps are read from isomorphisms. -/
theorem endpointProbe_inverse_square {X X' : Type u₁} {Y Y' : Type u₂}
    (α : X ≃ Y) (α' : X' ≃ Y') (keepX : X' → X) (keepY : Y' → Y)
    (forward : ∀ x, keepY (α' x) = α (keepX x)) (y : Y') :
    keepX (α'.symm y) = α.symm (keepY y) := by
  apply α.injective
  rw [α.apply_symm_apply, ← forward, α'.apply_symm_apply]

/-- Coordinates of retained basis probes agree after restriction. The two
support equations identify the original input vector and the original output
coordinate for each retained slot. -/
theorem endpointProbeValues_retained
    {X X' : Type u₁} {Y Y' : Type u₂} {K : Type u}
    {σ σ' : Type u₃} {τ τ' : Type u₄}
    (α : X ≃ Y) (α' : X' ≃ Y') (keepX : X' → X) (keepY : Y' → Y)
    (forward : ∀ x, keepY (α' x) = α (keepX x))
    (slotF : σ' → σ) (slotR : τ' → τ)
    (f : σ → X × (Y → K)) (r : τ → Y × (X → K))
    (f' : σ' → X' × (Y' → K)) (r' : τ' → Y' × (X' → K))
    (keepF : ∀ i, (f (slotF i)).1 = keepX (f' i).1 ∧
      (f' i).2 = (f (slotF i)).2 ∘ keepY)
    (keepR : ∀ i, (r (slotR i)).1 = keepY (r' i).1 ∧
      (r' i).2 = (r (slotR i)).2 ∘ keepX) :
    endpointProbeValues α' f' r' =
      endpointProbeValues α f r ∘ Sum.map slotF slotR := by
  funext slot
  cases slot with
  | inl i =>
      change (f' i).2 (α' (f' i).1) = (f (slotF i)).2 (α (f (slotF i)).1)
      rw [(keepF i).1, (keepF i).2, Function.comp_apply, forward]
  | inr i =>
      change (r' i).2 (α'.symm (r' i).1) = (r (slotR i)).2 (α.symm (r (slotR i)).1)
      rw [(keepR i).1, (keepR i).2, Function.comp_apply,
        endpointProbe_inverse_square α α' keepX keepY forward]

/-- The retained polynomial specializes along the original chart algebra
map, and its variables evaluate at exactly the retained entries. -/
theorem eval₂_retained_polynomial
    {A A' K : Type u} [CommSemiring A] [CommSemiring A'] [CommSemiring K]
    {σ : Type u₁} {τ : Type u₂} (ξ : A' →+* A) (f : A →+* K)
    (slot : σ → τ) (old : τ → K) (retained : σ → K) (h : retained = old ∘ slot)
    (p : MvPolynomial σ A') :
    MvPolynomial.eval₂ (f.comp ξ) retained p =
      MvPolynomial.eval₂ f old (MvPolynomial.rename slot (MvPolynomial.map ξ p)) := by
  rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, h]

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
