import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointMatrixCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficient

/-! # Two directions of the actual endpoint matrix under a comparison -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialTotalTerminals

/-- If a comparison preserves sorts and is the identity on all the
vectors of a fixed sort, it preserves every entry read at that sort. -/
theorem endpointProbeCoordinate_of_fixed {σ : Type u} {m : σ → ℕ}
    (K : Type u) [CommRing K] (e : Σ s, Fin (m s))
    (g : (Σ s, Fin (m s) → K) → (Σ s, Fin (m s) → K))
    (sort : ∀ p, (g p).1 = p.1) (fixed : ∀ x, g ⟨e.1, x⟩ = ⟨e.1, x⟩)
    (p : Σ s, Fin (m s) → K) :
    endpointProbeCoordinate K e (g p) = endpointProbeCoordinate K e p := by
  classical
  rcases p with ⟨s, x⟩
  by_cases h : s = e.1
  · subst s
    exact congrArg (endpointProbeCoordinate K e) (fixed x)
  · have h' : (g ⟨s, x⟩).1 ≠ e.1 := fun eq => h ((sort _).symm.trans eq)
    simp only [endpointProbeCoordinate, dif_neg h, dif_neg h']

/-- If the two endpoint identifications satisfy their actual comparison
triangle, the forward entry retains a fixed input vector and the inverse
entry retains a fixed output coordinate. -/
theorem endpointProbeValues_of_comparison
    {X Y Z : Type u} {K : Type u} (a : X ≃ Z) (b : Y ≃ Z) (g : X → Y)
    (triangle : ∀ p, b (g p) = a p)
    (p : X) (q : Y) (r : Z) (read : Z → K) (readX : X → K) (readY : Y → K)
    (basis : g p = q) (coordinate : ∀ x, readY (g x) = readX x) :
    read (a p) = read (b q) ∧ readX (a.symm r) = readY (b.symm r) := by
  constructor
  · rw [← basis, triangle]
  · rw [← coordinate]
    apply congrArg readY
    apply b.injective
    rw [triangle, a.apply_symm_apply, b.apply_symm_apply]

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) {D D' E : IndexedSemanticDiagram P (R := R)} (v : Q.Vertex)

/-- The whole native comparison triangle induces the same triangle of the
prescribed-rank state functions. -/
theorem externalEndpointPointEquiv_triangle
    (g : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P D'.1) Q (same D'.1) D'.2 v)
    (a : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
    (b : totalAtShape (P D'.1) Q (same D'.1) D'.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
    (h : g.hom ≫ b.hom = a.hom) (K : Type u) [CommRing K] [Algebra R K]
    (p : Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) :
    externalEndpointPointEquiv P Q same v b K (externalEndpointPointEquiv P Q same v g K p) =
      externalEndpointPointEquiv P Q same v a K p := by
  have equal : g ≪≫ b = a := Iso.ext h
  simp only [externalEndpointPointEquiv_apply]
  exact congrFun ((externalEndpointPointReadout_trans P Q same v g b K).symm.trans
    (congrArg (fun f => externalEndpointPointReadout P Q same v f K) equal)) p

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
