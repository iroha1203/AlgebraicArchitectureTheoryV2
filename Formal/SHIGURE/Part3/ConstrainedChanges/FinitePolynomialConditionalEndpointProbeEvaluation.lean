import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShape
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointMatrixCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateBaseChange

/-! # Evaluation on the actual fixed-endpoint records

The matrix probes refer to the prescribed-rank charts of the complete
native identification. The coefficients are read from the original whole
diagram point by its existing relative chart equivalence.


## Implementation notes

Forward and inverse slots have different sources and outputs. The type
stores them separately so each variable uses the prescribed input basis
and output coordinate of its own matrix direction.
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
  forward (i : I) : ForwardSlot i →
    (Σ s, Fin (rankAtShape (P i) Q (same i) v s)) ×
      (Σ s, Fin (rankAtShape (P j) Q (same j) v s))
  reverse (i : I) : ReverseSlot i →
    (Σ s, Fin (rankAtShape (P j) Q (same j) v s)) ×
      (Σ s, Fin (rankAtShape (P i) Q (same i) v s))
  polynomial (i : I) : Fin q → MvPolynomial (ForwardSlot i ⊕ ReverseSlot i)
    (BaseRing (R := S) (P i))

variable {P Q same v j K q} [Algebra S K]

/-- The prescribed forward basis and output coordinate of each authored
slot, on the actual two original native rank charts. -/
def IndexedEndpointPolynomialProbes.forwardProbe
    (data : IndexedEndpointPolynomialProbes (S := S) P Q same v j q) (i : I)
    (s : data.ForwardSlot i) :=
  (endpointProbeBasis K (data.forward i s).1, endpointProbeCoordinate K (data.forward i s).2)

/-- The prescribed inverse basis and output coordinate use the same
endpoint isomorphism in its opposite direction. -/
def IndexedEndpointPolynomialProbes.reverseProbe
    (data : IndexedEndpointPolynomialProbes (S := S) P Q same v j q) (i : I)
    (s : data.ReverseSlot i) :=
  (endpointProbeBasis K (data.reverse i s).1, endpointProbeCoordinate K (data.reverse i s).2)

/-- Evaluate the same polynomial list at the canonical coefficient point of
the whole diagram and at the forward and inverse matrix probes. -/
def IndexedEndpointPolynomialProbes.value
    (data : IndexedEndpointPolynomialProbes (S := S) P Q same v j q)
    {i : I} (D : SemanticDiagram (P i) S)
    (α : (Σ s, Fin (rankAtShape (P i) Q (same i) v s) → K) ≃
      (Σ s, Fin (rankAtShape (P j) Q (same j) v s) → K)) : Fin q → K :=
  let coeff := (Algebra.ofId S K).comp ((semanticPointEquiv (R := S) (S := S) (P i)).symm D)
  fun l => MvPolynomial.eval₂ coeff.toRingHom
    (endpointProbeValues α (data.forwardProbe (K := K) i) (data.reverseProbe (K := K) i))
    (data.polynomial i l)

/-- Read one authored value at the canonical diagram coefficient point
and the two actual endpoint matrix directions. -/
theorem IndexedEndpointPolynomialProbes.value_apply
    (data : IndexedEndpointPolynomialProbes (S := S) P Q same v j q)
    {i : I} (D : SemanticDiagram (P i) S)
    (α : (Σ s, Fin (rankAtShape (P i) Q (same i) v s) → K) ≃
      (Σ s, Fin (rankAtShape (P j) Q (same j) v s) → K)) (l : Fin q) :
    data.value D α l = MvPolynomial.eval₂
      ((Algebra.ofId S K).comp ((semanticPointEquiv (R := S) (S := S) (P i)).symm D)).toRingHom
      (endpointProbeValues α (data.forwardProbe (K := K) i) (data.reverseProbe (K := K) i))
      (data.polynomial i l) :=
  rfl

/-- Two authored observations at one fixed prescribed coordinate. The
first polynomial selects the forward entry and the second the inverse entry. -/
def fixedEndpointTwoEntryProbes (spec : PolynomialDiagramSpec k) (v₀ : spec.shape.Vertex)
    (j₀ : I) (e : Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s)) :
    IndexedEndpointPolynomialProbes (S := S) (fun _ : I => spec) spec.shape
      (fun _ => rfl) v₀ j₀ 2 where
  ForwardSlot _ := PUnit
  ReverseSlot _ := PUnit
  forward _ _ := (e, e)
  reverse _ _ := (e, e)
  polynomial _ l := if l = 0 then MvPolynomial.X (Sum.inl PUnit.unit)
    else MvPolynomial.X (Sum.inr PUnit.unit)

/-- The first authored slot is exactly the forward matrix entry. -/
theorem fixedEndpointTwoEntryProbes_value_zero
    (spec : PolynomialDiagramSpec k) (v₀ : spec.shape.Vertex) (i j₀ : I)
    (e : Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s)) (D : SemanticDiagram spec S)
    (α : (Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s) → K) ≃
      (Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s) → K)) :
    (fixedEndpointTwoEntryProbes (S := S) spec v₀ j₀ e).value (i := i) D α 0 =
      endpointProbeCoordinate K e (α (endpointProbeBasis K e)) := by
  simp only [IndexedEndpointPolynomialProbes.value_apply, fixedEndpointTwoEntryProbes, if_true,
    MvPolynomial.eval₂_X, endpointProbeValues, IndexedEndpointPolynomialProbes.forwardProbe]

/-- The nonzero slot in the two-entry list reads the inverse matrix entry. -/
theorem fixedEndpointTwoEntryProbes_value_ne_zero
    (spec : PolynomialDiagramSpec k) (v₀ : spec.shape.Vertex) (i j₀ : I)
    (e : Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s)) (D : SemanticDiagram spec S)
    (α : (Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s) → K) ≃
      (Σ s, Fin (rankAtShape spec spec.shape rfl v₀ s) → K)) (l : Fin 2) (nonzero : l ≠ 0) :
    (fixedEndpointTwoEntryProbes (S := S) spec v₀ j₀ e).value (i := i) D α l =
      endpointProbeCoordinate K e (α.symm (endpointProbeBasis K e)) := by
  simp only [IndexedEndpointPolynomialProbes.value_apply, fixedEndpointTwoEntryProbes, if_neg nonzero,
    MvPolynomial.eval₂_X, endpointProbeValues, IndexedEndpointPolynomialProbes.reverseProbe]

variable [Groupoid.{u} I] (T : OriginalDiagramIndex P Q same)
  (edge : Q.Edge) (side : EndpointChoice) (E : IndexedSemanticDiagram P (R := S))

local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "Fiber" => EndpointFiber F (Functor.obj F E)
local notation "dataV" => IndexedEndpointPolynomialProbes (S := S) P Q same
  (selectedVertex Q edge side) (Sigma.fst E) q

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
    ∀ x : Fiber, fixedEndpointProbeValue T edge side E (K := K) data x =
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
        fixedEndpointProbeValue T edge side E (K := K) data x = fixedEndpointProbeValue T edge side E (K := K) data y) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    Fiber ⥤ Discrete (Fin q → K) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact {
    obj := fun x => Discrete.mk (fixedEndpointProbeValue T edge side E (K := K) data x)
    map := fun f => eqToHom (congrArg Discrete.mk (invariant f)) }

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
