import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # The original polynomial edge readout for conditional candidates

This is the raw readout gate for Construction 8.8. Its groupoid is exactly
the completed main API indexedSemanticGroupoid at the supplied original
P/Q/same/T. The type and implementation each install that same groupoid
explicitly, as the owning evaluation API does. Every original index arrow
and every whole native comparison remains in its original Hom type.

Implementation notes: the original edge is the actual change, and its
comparison square uses the two shared original vertex isomorphisms. No
completed readout, endpoint equivalence, or completeness proof is an input.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditional

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- The original edge and the original all-Hom comparison squares determine
the actual polynomial change readout. The selected groupoid is fixed in
both the result type and the implementation, without instance inference
from the sigma object carrier alone. -/
def edgeReadout (edge : Q.Edge) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤
      ChangeGroupoid (TotalCategory (polynomialTotalSemantics R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact {
    obj := fun D => change _ ((T.nativeData (R := R)).edge D.1 D.2 edge)
    map := fun γ =>
      ⟨Arrow.isoMk (γ.vertexIso edge.1) (γ.vertexIso edge.2.1) (γ.square edge)⟩
    map_id := fun D => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl
    map_comp := fun γ δ => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl }

/-- Every original whole comparison reads its same original source map. -/
@[simp] theorem edgeReadout_map_left (edge : Q.Edge) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {D E : IndexedSemanticDiagram P (R := R)} (γ : D ⟶ E),
      ((edgeReadout (R := R) P Q same T edge).map γ).iso.hom.left =
        (γ.vertexIso edge.1).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro D E γ
  rfl

/-- Every original whole comparison reads its same original target map. -/
@[simp] theorem edgeReadout_map_right (edge : Q.Edge) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {D E : IndexedSemanticDiagram P (R := R)} (γ : D ⟶ E),
      ((edgeReadout (R := R) P Q same T edge).map γ).iso.hom.right =
        (γ.vertexIso edge.2.1).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro D E γ
  rfl

/-- Either endpoint of the same actual original edge uses exactly the
owning main groupoid and its entire original native Hom family. -/
def endpoint (edge : Q.Edge) (side : EndpointChoice) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤
      ModelGroupoid (TotalCategory (polynomialTotalSemantics R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact edgeReadout (R := R) P Q same T edge ⋙ side.functor _

end SHIGURE.ConstrainedChanges.FinitePolynomialConditional

universe e

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditional

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {E : Type e}
  (evaluation :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    EndpointFiber (endpoint (R := R) P Q same T edge side) a ⥤ Discrete E)
  (V : Set E)

/-- Equation (8.1) on every independent whole native diagram. The same
single original realization a_R and its full endpoint identification are
retained, and the evaluation can depend on that identification. -/
abbrev Solutions :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  ConditionalFiber (endpoint (R := R) P Q same T edge side) a evaluation V

/-- Every independent whole diagram, every full chosen endpoint
identification, and every permitted computed value gives a solution.
No restriction to identity identifications or fixed index arrows occurs. -/
def solution (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (α : (endpoint (R := R) P Q same T edge side).obj D ≅ a) →
    (value : V) →
    (computed : (evaluation.obj (endpointFiberObj _ a D α)).as = value.val) →
    Solutions P Q same T edge side a evaluation V := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro α value computed
  exact conditionalFiberObj _ a evaluation V D α value computed

/-- All compatible native comparisons are recovered from the original
whole Hom type and precisely its fixed-identification equation. -/
def comparisonEquiv :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (x y : Solutions P Q same T edge side a evaluation V) →
    (x ⟶ y) ≃
      {γ : x.fst.fst ⟶ y.fst.fst //
        (endpoint (R := R) P Q same T edge side).map γ ≫ y.fst.iso.hom = x.fst.iso.hom} := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x y
  exact {
    toFun := fun f => ⟨f.fst.fst, endpointFiber_hom_condition _ a f.fst⟩
    invFun := fun γ =>
      evaluatedHomEquiv evaluation V x y (endpointFiberHom _ a γ.val γ.property)
    left_inv := fun f => by
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · rfl
        · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    right_inv := fun γ => Subtype.ext rfl }

/-- Theorem 8.6 itself supplies candidate recovery on the same endpoint
fiber. Its all-object/all-Hom equivalence is constructed from P/Q/same/T,
rather than accepted as a new caller completeness assumption. -/
def candidateEndpoint :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    EndpointFiber
        ((indexedDiagramEvaluationEquivalence (R := R) P Q same T).functor ⋙
          endpoint (R := R) P Q same T edge side) a ⥤
      EndpointFiber (endpoint (R := R) P Q same T edge side) a := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact candidateEndpointComparison
    (indexedDiagramEvaluationEquivalence (R := R) P Q same T)
    (endpoint (R := R) P Q same T edge side) a

/-- Evaluate every original arithmetic candidate and comparison word with
the same full fixed identification and the same evaluated subset condition. -/
def candidateConditionalFunctor :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    EvaluatedFiber
      (P := EndpointFiber
        ((indexedDiagramEvaluationEquivalence (R := R) P Q same T).functor ⋙
          endpoint (R := R) P Q same T edge side) a)
      (candidateEndpoint P Q same T edge side a ⋙ evaluation) V ⥤
      Solutions P Q same T edge side a evaluation V := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact pullbackMap (candidateEndpoint P Q same T edge side a)
    (𝟭 (Discrete E)) (𝟭 (Discrete V)) (Iso.refl _) (Iso.refl _)

/-- Corollary 8.9: every original independent solution and compatible
native comparison is recovered from all original syntax candidates. -/
theorem candidateConditionalFunctor_isEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (candidateConditionalFunctor P Q same T edge side a evaluation V).IsEquivalence := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact candidateConditionalComparison_isEquivalence
    (indexedDiagramEvaluationEquivalence (R := R) P Q same T)
    (endpoint (R := R) P Q same T edge side) a evaluation V

/-- The actual finite-free conditional equivalence uses the completed
coefficient extraction, full-GL recovery, and the two original pullbacks. -/
def candidateConditionalEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    EvaluatedFiber
      (P := EndpointFiber
        ((indexedDiagramEvaluationEquivalence (R := R) P Q same T).functor ⋙
          endpoint (R := R) P Q same T edge side) a)
      (candidateEndpoint P Q same T edge side a ⋙ evaluation) V ≌
      Solutions P Q same T edge side a evaluation V := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := candidateConditionalFunctor_isEquivalence P Q same T edge side a evaluation V
  exact (candidateConditionalFunctor P Q same T edge side a evaluation V).asEquivalence

/-- The isomorphism-expanded strict display retains the whole original
diagram while fixing the actual endpoint and its identification strictly. -/
abbrev StrictSolutions :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  EvaluatedFiber
    ((strictEndpointPresentation (edgeReadout (R := R) P Q same T edge) side a).functor ⋙
      evaluation) V

/-- The second stage of Corollary 8.9 reuses actual-arrow replacement on
the same independent whole diagrams; internal closure is not assumed. -/
def strictEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    StrictSolutions P Q same T edge side a evaluation V ≌
      Solutions P Q same T edge side a evaluation V := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact evaluatedPresentation
    (strictEndpointPresentation (edgeReadout (R := R) P Q same T edge) side a)
    evaluation V

/-- Two-stage recovery from every original polynomial word to the strict
display passes through the independently defined semantic solution groupoid. -/
def candidateStrictEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    EvaluatedFiber
      (P := EndpointFiber
        ((indexedDiagramEvaluationEquivalence (R := R) P Q same T).functor ⋙
          endpoint (R := R) P Q same T edge side) a)
      (candidateEndpoint P Q same T edge side a ⋙ evaluation) V ≌
      StrictSolutions P Q same T edge side a evaluation V := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (candidateConditionalEquivalence P Q same T edge side a evaluation V).trans
    (strictEquivalence P Q same T edge side a evaluation V).symm

/-- Strict restoration leaves the entire independent whole diagram intact. -/
theorem strictEquivalence_record :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ (x : Solutions P Q same T edge side a evaluation V),
      ((strictEquivalence P Q same T edge side a evaluation V).inverse.obj x).fst.obj.fst.fst =
        x.fst.fst := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditional
