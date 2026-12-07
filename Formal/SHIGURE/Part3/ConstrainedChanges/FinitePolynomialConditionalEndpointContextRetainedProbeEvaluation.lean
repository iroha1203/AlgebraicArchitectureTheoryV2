import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRetainedCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointProbeEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextEvaluation

/-! # Retained evaluation on the actual supported endpoint context functor -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals PolynomialSupportedTerminals
  FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "vertex" => selectedVertex Q edge side

variable
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable (A : IndexedContextInput P Q same T U) (E : IndexedSemanticDiagram P (R := R))

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "ctxEndpoint" => FinitePolynomialConditional.endpoint (R := R) Cctx Q same TCctx edge side
local notation "ctxFunctor" => indexedSemanticContextFunctor (R := R) P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
variable {K : Type u} [CommRing K] [Algebra R K] {q : ℕ}
  (original : IndexedEndpointPolynomialProbes (S := R) P Q same
    (selectedVertex Q edge side) (Sigma.fst E) q)
  (retained : IndexedEndpointPolynomialProbes (S := R)
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport) Q same (selectedVertex Q edge side) (Sigma.fst E) q)

local notation "ξ" => indexedContextRelativeChartMap (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "keep" => fun i => contextRankPointsForget (P i) (U i) (trees i) (closed i)
  (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) K vertex
local notation "sortKeep" => fun i => contextSortForget (P i) (U i) (trees i) (closed i)
  (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) vertex
local notation "rankKeep" => fun i => congrFun (contextRankAtShape
  (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i)
  (extraSupport i) (unitSupport i) Q (same i) vertex)
local notation "indexKeep" => fun i => endpointProbeCoordinateForget ((sortKeep) i) ((rankKeep) i)
local notation "oldAlpha" => fixedEndpointAlphaAtShape P Q same T edge side E
local notation "newAlpha" => supportedEndpointContextAlpha P Q same T edge side U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E

/-- The authored variable renaming and coefficient lift of one retained
polynomial presentation. The support conditions concern input and output coordinate indices, and polynomial syntax at the original indices.

Transport of probe syntax is verified as an equality of renamed polynomials. Combined with the actual chart map, it proves equality of their values in every test algebra. -/
structure IndexedEndpointPolynomialProbeSupport where
  forwardSlot (i : I) : retained.ForwardSlot i → original.ForwardSlot i
  reverseSlot (i : I) : retained.ReverseSlot i → original.ReverseSlot i
  forward_retained (i : I) (j : retained.ForwardSlot i) :
    original.forward i (forwardSlot i j) =
      ((indexKeep) i (retained.forward i j).1, (indexKeep) E.1 (retained.forward i j).2)
  reverse_retained (i : I) (j : retained.ReverseSlot i) :
    original.reverse i (reverseSlot i j) =
      ((indexKeep) E.1 (retained.reverse i j).1, (indexKeep) i (retained.reverse i j).2)
  polynomial_lift (i : I) (j : Fin q) :
    original.polynomial i j = MvPolynomial.rename (Sum.map (forwardSlot i) (reverseSlot i))
      (MvPolynomial.map ((ξ) i).toRingHom (retained.polynomial i j))

omit [Groupoid I] in
/-- The canonical coefficient point of the retained whole diagram is the
same original coefficient point composed with the actual relative chart map. -/
private theorem contextProbeCoefficient (D : IndexedSemanticDiagram P (R := R)) :
    (semanticPointEquiv (R := R) (S := R) (Cctx D.1)).symm (ctx D).2 =
      ((semanticPointEquiv (R := R) (S := R) (P D.1)).symm D.2).comp ((ξ) D.1) := by
  let f := (semanticPointEquiv (R := R) (S := R) (P D.1)).symm D.2
  let e := semanticPointEquiv (R := R) (S := R) (Cctx D.1)
  apply e.injective
  rw [e.apply_symm_apply]
  have h := supportedDiagramRelativeChartMap_specialize (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) f
  change e (f.comp ((ξ) D.1)) = _ at h
  rw [show (semanticPointEquiv (R := R) (S := R) (P D.1)) f = D.2 from
    (semanticPointEquiv (R := R) (S := R) (P D.1)).apply_symm_apply D.2] at h
  exact h.symm

local notation "markedObject" => supportedEndpointContextObject P Q same T edge side U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E

/-- The two prescribed polynomial evaluations have equal values on the same
original marked record and its actual supported transport. The support data
identifies the retained matrix coordinates and the original polynomial lift.
The mark identifies the original quotient arrow at this object.
The functor uses supported quotient derivations separately on comparison arrows. -/
theorem supportedEndpointContext_probeValue
    (slots : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E original retained)
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    fixedEndpointProbeValue TCctx edge side (ctx E) (K := K) retained (markedObject x) =
      fixedEndpointProbeValue T edge side E (K := K) original x.1 := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  let D := x.1.fst
  have h : fixedEndpointAlphaAtShape Cctx Q same TCctx edge side (ctx E) (markedObject x) =
      newAlpha x :=
    fixedEndpointAlphaAtShape_of_shape Cctx Q same TCctx edge side (ctx D) (ctx E) (newAlpha x)
  simp only [fixedEndpointProbeValue_formula, h]
  change retained.value (i := D.1) (ctx D).2
      (externalEndpointPointEquiv Cctx Q same (D := ctx D) (E := ctx E) vertex (newAlpha x) K) =
    original.value (i := D.1) D.2
      (externalEndpointPointEquiv P Q same (D := D) (E := E) vertex (oldAlpha x.1) K)
  funext l
  simp only [IndexedEndpointPolynomialProbes.value_apply]
  rw [contextProbeCoefficient P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport D, ← AlgHom.comp_assoc, slots.polynomial_lift]
  have sortInjective (i : I) : Function.Injective ((sortKeep) i) :=
    contextSortForget_injective (P i) (U i) (trees i) (closed i) (fixedSorts i)
      (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) vertex
  have forwardRetained (j : retained.ForwardSlot D.1) :
      (original.forwardProbe (K := K) D.1 (slots.forwardSlot D.1 j)).1 =
        (keep) D.1 (retained.forwardProbe (K := K) D.1 j).1 ∧
      (retained.forwardProbe (K := K) D.1 j).2 =
        (original.forwardProbe (K := K) D.1 (slots.forwardSlot D.1 j)).2 ∘ (keep) E.1 := by
    simp only [IndexedEndpointPolynomialProbes.forwardProbe, slots.forward_retained D.1 j]
    exact ⟨(endpointProbeBasis_forget ((sortKeep) D.1) ((rankKeep) D.1) K _).symm,
      funext fun x => (endpointProbeCoordinate_forget ((sortKeep) E.1) ((rankKeep) E.1) K
        (sortInjective E.1) _ x).symm⟩
  have reverseRetained (j : retained.ReverseSlot D.1) :
      (original.reverseProbe (K := K) D.1 (slots.reverseSlot D.1 j)).1 =
        (keep) E.1 (retained.reverseProbe (K := K) D.1 j).1 ∧
      (retained.reverseProbe (K := K) D.1 j).2 =
        (original.reverseProbe (K := K) D.1 (slots.reverseSlot D.1 j)).2 ∘ (keep) D.1 := by
    simp only [IndexedEndpointPolynomialProbes.reverseProbe, slots.reverse_retained D.1 j]
    exact ⟨(endpointProbeBasis_forget ((sortKeep) E.1) ((rankKeep) E.1) K _).symm,
      funext fun x => (endpointProbeCoordinate_forget ((sortKeep) D.1) ((rankKeep) D.1) K
        (sortInjective D.1) _ x).symm⟩
  exact indexedContextExternalEndpoint_retained_evaluation P Q same T U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x.2.val vertex (oldAlpha x.1)
    x.2.property K (slots.forwardSlot D.1) (slots.reverseSlot D.1)
    (original.forwardProbe (K := K) D.1) (original.reverseProbe (K := K) D.1)
    (retained.forwardProbe (K := K) D.1) (retained.reverseProbe (K := K) D.1)
    forwardRetained reverseRetained _ (retained.polynomial D.1 l)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
