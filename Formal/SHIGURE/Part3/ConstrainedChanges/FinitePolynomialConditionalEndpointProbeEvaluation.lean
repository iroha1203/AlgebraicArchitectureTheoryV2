import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShape
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateBaseChange

/-! # Evaluation on the actual fixed-endpoint records

The matrix probes refer to the prescribed-rank charts of the complete
native identification. The coefficients are read from the original whole
diagram point by its existing relative chart equivalence.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals FinitePolynomialCandidateBaseChange

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (v : Q.Vertex) (j : I)
  (K : Type u) [CommRing K] (q : ℕ)

/-- Labelled inputs and coordinate readouts for a finite family of
polynomials in the original forward and inverse matrix entries. -/
structure IndexedEndpointPolynomialProbes where
  ForwardSlot : I → Type u
  ReverseSlot : I → Type u
  forward (i : I) : ForwardSlot i → (Σ s, Fin (rankAtShape (P i) Q (same i) v s) → K) ×
    ((Σ s, Fin (rankAtShape (P j) Q (same j) v s) → K) → K)
  reverse (i : I) : ReverseSlot i → (Σ s, Fin (rankAtShape (P j) Q (same j) v s) → K) ×
    ((Σ s, Fin (rankAtShape (P i) Q (same i) v s) → K) → K)
  polynomial (i : I) : Fin q → MvPolynomial (ForwardSlot i ⊕ ReverseSlot i)
    (BaseRing (R := S) (P i))

variable {P Q same v j K q} [Algebra S K]

/-- Evaluate the same polynomial list at the canonical coefficient point of
the whole diagram and at the forward and inverse matrix probes. -/
def IndexedEndpointPolynomialProbes.value
    (data : IndexedEndpointPolynomialProbes (S := S) P Q same v j K q)
    {i : I} (D : SemanticDiagram (P i) S)
    (α : (Σ s, Fin (rankAtShape (P i) Q (same i) v s) → K) ≃
      (Σ s, Fin (rankAtShape (P j) Q (same j) v s) → K)) : Fin q → K :=
  let coeff := (Algebra.ofId S K).comp ((semanticPointEquiv (R := S) (S := S) (P i)).symm D)
  fun l => MvPolynomial.eval₂ coeff.toRingHom
    (endpointProbeValues α (data.forward i) (data.reverse i)) (data.polynomial i l)

variable [Groupoid.{u} I] (T : OriginalDiagramIndex P Q same)
  (edge : Q.Edge) (side : EndpointChoice) (E : IndexedSemanticDiagram P (R := S))

local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "Fiber" => EndpointFiber F (Functor.obj F E)
local notation "dataV" => IndexedEndpointPolynomialProbes (S := S) P Q same
  (selectedVertex Q edge side) (Sigma.fst E) K q

/-- Evaluate on the original record and its actual whole fixed-endpoint
identification. Both native state maps are read by the prescribed-rank charts. -/
def fixedEndpointProbeValue (data : dataV) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    Fiber → Fin q → K := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x
  exact data.value x.fst.2 (externalEndpointPointEquiv P Q same (selectedVertex Q edge side)
    (fixedEndpointAlphaAtShape P Q same T edge side E x) K)

/-- The chosen polynomial data is evaluated on the canonical coefficient
point and the actual identification, prior to using comparison invariance. -/
theorem fixedEndpointProbeValue_formula (data : dataV) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ∀ x : Fiber, fixedEndpointProbeValue T edge side E data x =
      data.value x.fst.2 (externalEndpointPointEquiv P Q same (selectedVertex Q edge side)
        (fixedEndpointAlphaAtShape P Q same T edge side E x) K) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x
  rfl

/-- The invariance condition of Construction 8.8 equips the actual
evaluation on original records with its discrete comparison action. -/
def fixedEndpointProbeEvaluation (data : dataV)
    (invariant : letI := indexedSemanticGroupoid (R := S) P Q same T
      ∀ {x y : Fiber}, (x ⟶ y) →
        fixedEndpointProbeValue T edge side E data x = fixedEndpointProbeValue T edge side E data y) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    Fiber ⥤ Discrete (Fin q → K) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact {
    obj := fun x => Discrete.mk (fixedEndpointProbeValue T edge side E data x)
    map := fun f => eqToHom (congrArg Discrete.mk (invariant f)) }

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
