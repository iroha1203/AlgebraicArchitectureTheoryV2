import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContextFunctor

/-! # Whole native and context terminals for original polynomial diagrams

Original independent models and their original retained proof trees determine
the supported finite diagrams, all simultaneous native comparisons, and the
same indexed arithmetic and comparison-word evaluation. Shared occurrences,
fixed data, independent parameters, polynomial tests and unit inverses are
read from the original inputs.

Implementation notes: common-shape equality transports keep the same original
models and Homs. The existing full-Hom matrix/evaluation interfaces supply
literal extraction and word transport. Coefficient and context maps reuse the
original native point functions and owning coherence maps.
-/

universe u
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Extract the literal original coefficient record from every independent
indexed native diagram and every full original comparison. The map is
derived from the established native/GL Hom bijection at the same index. -/
def indexedSemanticExtraction :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ IndexedDiagramCandidate P R := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  let E := indexedCandidateEvaluation (R := R) P Q same T
  let hE := indexedCandidateEvaluationFullyFaithful (R := R) P Q same T
  letI : E.Faithful := hE.faithful
  refine Functor.Faithful.div (𝟭 (IndexedSemanticDiagram P (R := R))) E
    (indexedSemanticCandidate (R := R) P)
    (indexedSemanticCandidate_object (R := R) P)
    (fun {D F} a => hE.preimage
      (eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a ≫
        eqToHom (indexedSemanticCandidate_object (R := R) P F).symm)) ?_
  intro D F a
  rw [Functor.FullyFaithful.map_preimage]
  exact (conj_eqToHom_iff_heq _ _
    (indexedSemanticCandidate_object (R := R) P D)
    (indexedSemanticCandidate_object (R := R) P F)).1 rfl

/-- Literal all-object extraction followed by the same arbitrary-Hom
evaluation recovers each independent native object and native comparison. -/
def indexedSemanticExtractionIso :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    indexedSemanticExtraction (R := R) P Q same T ⋙
      indexedCandidateEvaluation (R := R) P Q same T ≅
        𝟭 (IndexedSemanticDiagram P (R := R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  refine NatIso.ofComponents
    (fun D => eqToIso (indexedSemanticCandidate_object (R := R) P D)) ?_
  intro D E a
  change (indexedCandidateEvaluation (R := R) P Q same T).map
      ((indexedCandidateEvaluationFullyFaithful (R := R) P Q same T).preimage
        (eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a ≫
          eqToHom (indexedSemanticCandidate_object (R := R) P E).symm)) ≫
        eqToHom (indexedSemanticCandidate_object (R := R) P E) =
      eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a
  rw [Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The same actual context action on full GL candidates is obtained by
original evaluation, the derived arbitrary-native-Hom context functor and
literal original coefficient extraction. -/
def indexedCandidateContextFunctor (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    IndexedDiagramCandidate P R ⥤ IndexedDiagramCandidate Cctx R := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact (indexedCandidateEvaluation (R := R) P Q same T ⋙
    indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) ⋙
      indexedSemanticExtraction (R := R) Cctx Q same (TCctx A)

/-- The candidate context functor has the same literal original root value
as the actual heterogeneous arithmetic substitution, at the same index. -/
theorem indexedCandidateContextFunctor_object (A : IndexedContextInput P Q same T U)
    (c : IndexedDiagramCandidate P R) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj c =
      (⟨c.1, diagramContextCandidate (P c.1) (U c.1) (trees c.1) (closed c.1)
        (fixedSorts c.1) (fixedTotals c.1) (fixedQuantities c.1)
        (extraSupport c.1) (unitSupport c.1) c.2.toSemantic⟩ : IndexedDiagramCandidate Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  rfl

/-- Candidate evaluation commutes with context restriction on all original
cross-index full GL Homs, not just their individual vertex projections. -/
def indexedCandidateContextEvaluationIso (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
      indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A) ≅
        indexedCandidateEvaluation (R := R) P Q same T ⋙
          indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  let W := indexedCandidateEvaluation (R := R) P Q same T ⋙
    indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let X := indexedSemanticExtraction (R := R) Cctx Q same (TCctx A)
  let E := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  exact Functor.associator W X E ≪≫
    CategoryTheory.Functor.isoWhiskerLeft W
      (indexedSemanticExtractionIso (R := R) Cctx Q same (TCctx A)) ≪≫
        Functor.rightUnitor W

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

local notation "subCtx" => indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "dataCtx" => indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "soundCtx" => indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "candidateCtx" => indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Substitute the actual heterogeneous original arithmetic tree, retaining
its original index tag and each retained assembly node. -/
def indexedContextSyntaxObject (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    SyntaxGroupoid (indexedDiagramPresentation P R) →
      SyntaxGroupoid (indexedDiagramPresentation Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x
  exact (CategoryTheory.Quotient.functor (RecordComparisonRelation (indexedDiagramRules Cctx R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (indexedDiagramRules Cctx R)))).obj
        ⟨(subCtx).candidate dataCtx soundCtx x.as.as.candidate⟩)

/-- Recursive evaluation of the same substituted tree gives the same
native-derived full candidate context value. -/
theorem indexedContextSyntaxObject_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ (x : SyntaxGroupoid (indexedDiagramPresentation P R)),
      (indexedDiagramNormalFormFunctor Cctx R).obj (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) =
        (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).obj x := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x
  change ((subCtx).candidate dataCtx soundCtx x.as.as.candidate).eval = _
  rw [indexedDiagramContextSubstitution_candidate]
  exact (indexedCandidateContextFunctor_object (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
    x.as.as.candidate.eval).symm

/-- All original comparison words are transported at their actual substituted
tree endpoints, through the established full-Hom normal form. -/
def indexedContextSyntaxArrow (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ {x y : SyntaxGroupoid (indexedDiagramPresentation P R)}, (x ⟶ y) →
      (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x ⟶ indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x y f
  exact (indexedDiagramNormalFormFullyFaithful Cctx R).preimage
    (eqToHom (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) ≫
      (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).map f ≫
        eqToHom (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y).symm)

/-- Every whole substituted word evaluates to its same full context comparison,
including products, inverse words and arbitrary original index arrows. -/
theorem indexedContextSyntaxArrow_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ {x y : SyntaxGroupoid (indexedDiagramPresentation P R)} (f : x ⟶ y),
      (indexedDiagramNormalFormFunctor Cctx R).map (indexedContextSyntaxArrow (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f) ≍
        (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).map f := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x y f
  rw [indexedContextSyntaxArrow, (indexedDiagramNormalFormFullyFaithful Cctx R).map_preimage]
  exact (conj_eqToHom_iff_heq _ _ (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y)).1 rfl

/-- The actual original tree substitution and full comparison-word action
form one syntax functor. Functor laws reuse the existing faithful division. -/
def indexedContextSyntaxFunctor (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    SyntaxGroupoid (indexedDiagramPresentation P R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact Functor.Faithful.div (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A)
    (indexedDiagramNormalFormFunctor Cctx R) (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextSyntaxArrow (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)
    (fun {_ _} {f} => indexedContextSyntaxArrow_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f)

/-- Evaluation commutes with the actual original heterogeneous substitution
on every original arithmetic object and every full comparison word. -/
theorem indexedContextSyntaxFunctor_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙ indexedDiagramNormalFormFunctor Cctx R =
      indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  apply Functor.hext
  · exact indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  · intro x y f
    exact indexedContextSyntaxArrow_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f

/-- The same Hpoly indexed syntax evaluation is natural for supported context
restriction on all original independent native objects and all cross-index
comparisons. No target equivalence or state action is an input. -/
def indexedContextNativeEvaluationIso (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙ indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A) ≅
      indexedDiagramEvaluation (R := R) P Q same T ⋙
        indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  let F := indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let S := indexedDiagramNormalFormFunctor P R
  let QF := indexedDiagramNormalFormFunctor Cctx R
  let E0 := indexedCandidateEvaluation (R := R) P Q same T
  let E1 := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  let C := indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let N := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  exact (Functor.associator F QF E1).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (eqToIso (indexedContextSyntaxFunctor_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)) E1 ≪≫
    Functor.associator S C E1 ≪≫
    CategoryTheory.Functor.isoWhiskerLeft S
      (indexedCandidateContextEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) ≪≫
        (Functor.associator S E0 N).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialIndexedCoefficients

variable {k : Type u} [CommRing k]
variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport


/-- Retained names and their full prescribed vectors, independent of the
coefficient ring and of the values in any original model. -/
def contextRankPointsForget (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (K : Type u) (v : Q.Vertex) :
    (Σ s, Fin (rankAtShape Cspec Q same v s) → K) →
      (Σ s, Fin (rankAtShape P Q same v s) → K)
  | ⟨s,x⟩ => ⟨contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same v s,
    cast (congrArg (fun n => Fin n → K)
      (congrFun (contextRankAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport Q same v) s)) x⟩

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The actual context forgetting map has exactly that same full-vector
readout in the existing prescribed-rank charts. -/
theorem diagramContextPointsForget_chart
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
    (p : Σ s, Fin (rankAtShape Cspec Q same v s) → K) :
    diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v
      (originalPointEquiv Cspec Q same K
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) v p) =
      originalPointEquiv P Q same K D v
        (contextRankPointsForget P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport Q same K v p) := by
  cases same
  rcases p with ⟨s,x⟩
  dsimp only [diagramContextPointsForgetAtShape, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rfl

/-- The chart retains all original context points. Its injectivity is the
already established actual retained-name forgetting injectivity. -/
theorem contextRankPointsForget_injective
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) :
    Function.Injective (contextRankPointsForget P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport Q same K v) := by
  intro p q h
  apply (originalPointEquiv Cspec Q same K
    (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport D) v).injective
  have injective : Function.Injective
      (diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport Q same D K v) :=
    (PolynomialIndexedPoints.eqToHom_injective K
      (originalTotalAtShape_eq P Q same D v).symm).comp
      ((contextPointsForget_injective D
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) K).comp
          (PolynomialIndexedPoints.eqToHom_injective K
            (contextTotalAtShape_eq P U trees closed fixedSorts fixedTotals fixedQuantities
              extraSupport unitSupport Q same D v)))
  apply injective
  change diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v _ =
    diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v _
  rw [diagramContextPointsForget_chart, diagramContextPointsForget_chart, h]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialIndexedCoefficients

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The same native point map in the existing original prescribed-rank
charts. This only reads the original full vertex Iso. -/
def indexedComparisonPointReadout
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    (Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) →
      (Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) :=
  (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
    PolynomialIndexedPoints.map K (a.vertexIso v).hom ∘
      originalPointEquiv (P D.1) Q (same D.1) K D.2 v

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "cmap" => indexedContextComparison P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "forget" => fun i K v => contextRankPointsForget (P i) (U i) (trees i) (closed i)
  (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) K v

/-- Actual context restriction commutes with the same full original point
readout, before or after any coefficient ring is chosen. -/
theorem indexedContextComparison_chart (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K]
    (p : Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) :
    forget E.1 K v (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p) =
      indexedComparisonPointReadout P Q same T a v K (forget D.1 K v p) := by
  apply (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).injective
  have source := diagramContextPointsForget_chart (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
    (unitSupport D.1) Q (same D.1) D.2 K v p
  have target := diagramContextPointsForget_chart (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) E.2 K v
      (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p)
  have whole := indexedContextVertexIso_points P Q same T U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport A a v K
      (originalPointEquiv (Cctx D.1) Q (same D.1) K (ctx D).2 v p)
  dsimp only [indexedComparisonPointReadout, Function.comp_apply] at target ⊢
  rw [← target]
  dsimp only [indexedContextObject, indexedDiagramContextSpecs]
  simp only [Equiv.apply_symm_apply]
  exact whole.trans (congrArg (PolynomialIndexedPoints.map K (a.vertexIso v).hom) source)

omit [Groupoid I] in
/-- The original whole context/coefficient model equality, at the same
original index. The coefficient implementation barriers only expose their
already proved literal original semantic coefficient objects here. -/
theorem indexedContextCoefficient_fiber (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) :
    (ctx (PolynomialIndexedCoefficients.object P b D)).2 =
      (PolynomialIndexedCoefficients.object Cctx b (ctx D)).2 := by
  change diagramContextSemantic (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) (PolynomialIndexedCoefficients.fiberObject P b D) =
    PolynomialIndexedCoefficients.fiberObject Cctx b (ctx D)
  rw [PolynomialIndexedCoefficients.fiberObject_eq, PolynomialIndexedCoefficients.fiberObject_eq]
  exact diagramContextSemantic_baseChange (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
    (unitSupport D.1) D.2 b

omit [Groupoid I] in
/-- Both original composite functors agree on every independent native
object, retaining its original index. -/
theorem indexedContextCoefficient_object (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) :
    ctx (PolynomialIndexedCoefficients.object P b D) =
      PolynomialIndexedCoefficients.object Cctx b (ctx D) :=
  congrArg (fun F : SemanticDiagram (Cctx D.1) S =>
    (⟨D.1,F⟩ : IndexedSemanticDiagram Cctx (R := S)))
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)

/-- All original native state maps in both orders of coefficient/context
change coincide in the same full prescribed-rank chart, on every algebra.
The arbitrary original index and χ/κ remain those of the original functors. -/
theorem indexedContextCoefficient_chart (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra S K] :
    indexedComparisonPointReadout Cctx Q same (TCctx A)
        (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a)) v K =
      indexedComparisonPointReadout Cctx Q same (TCctx A)
        (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a)) v K := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext p
  apply contextRankPointsForget_injective (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) (PolynomialIndexedCoefficients.object P b E).2 K v
  have original := comparison_chart_points P Q same T b a v K
  have selected := comparison_chart_points Cctx Q same (TCctx A) b (cmap A a) v K
  calc
    _ = indexedComparisonPointReadout P Q same T
        (PolynomialIndexedCoefficients.comparison P Q same T b a) v K (forget D.1 K v p) :=
      indexedContextComparison_chart P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A _ v K p
    _ = indexedComparisonPointReadout P Q same T a v K (forget D.1 K v p) :=
      congrFun original _
    _ = forget E.1 K v (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p) :=
      (indexedContextComparison_chart P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A a v K p).symm
    _ = _ := congrArg (forget E.1 K v) (congrFun selected p).symm

/-- Original full readouts compose through the existing native groupoid. -/
theorem indexedComparisonPointReadout_comp
    {D E F : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (c : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) E F)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    indexedComparisonPointReadout P Q same T (Comparison.trans a c) v K =
      indexedComparisonPointReadout P Q same T c v K ∘
        indexedComparisonPointReadout P Q same T a v K := by
  funext p
  dsimp only [indexedComparisonPointReadout, Comparison.trans, Iso.trans_hom, Function.comp_apply]
  rw [PolynomialIndexedPoints.map_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- A same-index original model equality has its identity original index. -/
theorem indexedComparisonFiberEq_index {i : I}
    {D E : SemanticDiagram (P i) R} (h : D = E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (eqToHom (congrArg (fun F : SemanticDiagram (P i) R =>
      (⟨i,F⟩ : IndexedSemanticDiagram P (R := R))) h)).index = 𝟙 i := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases h
  rfl

/-- An equality between the same original models changes no full-vector
coordinate in the original prescribed-rank chart. -/
theorem indexedComparisonFiberEq_chart {i : I}
    {D E : SemanticDiagram (P i) R} (h : D = E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    indexedComparisonPointReadout P Q same T
      (eqToHom (congrArg (fun F : SemanticDiagram (P i) R =>
        (⟨i,F⟩ : IndexedSemanticDiagram P (R := R))) h)) v K = id := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases h
  funext p
  change (originalPointEquiv (P i) Q (same i) K D v).symm
    (PolynomialIndexedPoints.map K (𝟙 _)
      (originalPointEquiv (P i) Q (same i) K D v p)) = p
  rw [PolynomialIndexedPoints.map_id]
  exact (originalPointEquiv (P i) Q (same i) K D v).symm_apply_apply p

/-- The actual original index and full point readouts determine the entire
native comparison, including every edge and the four original pin families. -/
theorem indexedComparisonPointReadout_ext
    {D E : IndexedSemanticDiagram P (R := R)}
    {a c : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E}
    (index : a.index = c.index)
    (points : ∀ (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K],
      indexedComparisonPointReadout P Q same T a v K =
        indexedComparisonPointReadout P Q same T c v K) : a = c := by
  apply Comparison.ext index
  funext v
  apply Iso.ext
  apply PolynomialIndexedPoints.hom_ext
  · exact (a.vertex_base v).trans
      ((congrArg (fun φ => (T.theory.toTheoryIndex.theory v).map φ) index).trans
        (c.vertex_base v).symm)
  · intro K inst alg
    funext p
    apply (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm.injective
    have read := congrFun (points v K)
      ((originalPointEquiv (P D.1) Q (same D.1) K D.2 v).symm p)
    simpa only [indexedComparisonPointReadout, Function.comp_apply, Equiv.apply_symm_apply] using read

/-- Arbitrary coefficient change and supported context restriction commute
on the same original whole native groupoids. Components are precisely the
original all-object context/base-change equality; naturality is proved on
every full original Hom and every target coefficient algebra. -/
def indexedSemanticContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    indexedSemanticCoefficientFunctor P Q same T b ⋙
        indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A ≅
      indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A ⋙
          indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  refine NatIso.ofComponents (fun D => eqToIso
    (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport b D)) ?_
  intro D E a
  apply indexedComparisonPointReadout_ext Cctx Q same (TCctx A)
  · change (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a)).index ≫
        (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport b E)).index =
      (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)).index ≫
          (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a)).index
    have sourceIndex := indexedComparisonFiberEq_index Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)
    have targetIndex := indexedComparisonFiberEq_index Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b E)
    rw [sourceIndex, targetIndex]
    change a.index ≫ 𝟙 E.1 = 𝟙 D.1 ≫ a.index
    rw [Category.comp_id, Category.id_comp]
  · intro v K inst alg
    change indexedComparisonPointReadout Cctx Q same (TCctx A)
        (Comparison.trans (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a))
          (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
            fixedQuantities extraSupport unitSupport b E))) v K =
      indexedComparisonPointReadout Cctx Q same (TCctx A)
        (Comparison.trans
          (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
            fixedQuantities extraSupport unitSupport b D))
          (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a))) v K
    have sourcePoints := indexedComparisonFiberEq_chart Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D) v K
    have targetPoints := indexedComparisonFiberEq_chart Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b E) v K
    rw [indexedComparisonPointReadout_comp, indexedComparisonPointReadout_comp,
      sourcePoints, targetPoints]
    simp only [Function.id_comp, Function.comp_id]
    exact indexedContextCoefficient_chart P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A b a v K

namespace EvaluationSquare

variable {C₀ C₁ C₂ C₃ D₀ D₁ D₂ D₃ : Type*}
  [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  [Category D₀] [Category D₁] [Category D₂] [Category D₃]

/-- Transport a proved whole square through the same four evaluation
comparisons. This does not choose objects, Homs or state actions. -/
def imageIso
    (E₀ : C₀ ⥤ D₀) (E₁ : C₁ ⥤ D₁) (E₂ : C₂ ⥤ D₂) (E₃ : C₃ ⥤ D₃)
    (F : C₀ ⥤ C₁) (G : C₀ ⥤ C₂) (H : C₁ ⥤ C₃) (J : C₂ ⥤ C₃)
    (f : D₀ ⥤ D₁) (g : D₀ ⥤ D₂) (h : D₁ ⥤ D₃) (j : D₂ ⥤ D₃)
    (eF : E₀ ⋙ f ≅ F ⋙ E₁) (eG : E₀ ⋙ g ≅ G ⋙ E₂)
    (eH : E₁ ⋙ h ≅ H ⋙ E₃) (eJ : E₂ ⋙ j ≅ J ⋙ E₃)
    (square : f ⋙ h ≅ g ⋙ j) : (F ⋙ H) ⋙ E₃ ≅ (G ⋙ J) ⋙ E₃ :=
  Functor.associator F H E₃ ≪≫
    Functor.isoWhiskerLeft F eH.symm ≪≫
    (Functor.associator F E₁ h).symm ≪≫
    Functor.isoWhiskerRight eF.symm h ≪≫
    Functor.associator E₀ f h ≪≫
    Functor.isoWhiskerLeft E₀ square ≪≫
    (Functor.associator E₀ g j).symm ≪≫
    Functor.isoWhiskerRight eG j ≪≫
    Functor.associator G E₂ j ≪≫
    Functor.isoWhiskerLeft G eJ ≪≫
    (Functor.associator G J E₃).symm

/-- Reflect a whole natural Iso through the established all-Hom evaluation
bijection; components and naturality use its same preimage, without new data. -/
def reflectIso (E : C₃ ⥤ D₃) (fully : E.FullyFaithful)
    {L M : C₀ ⥤ C₃} (e : L ⋙ E ≅ M ⋙ E) : L ≅ M := by
  refine NatIso.ofComponents (fun X => fully.preimageIso (e.app X)) ?_
  intro X Y a
  apply fully.map_injective
  simpa only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage] using e.hom.naturality a

end EvaluationSquare

/-- The same proved native coefficient/context square on every original
full GL candidate and every original comparison, transported through the existing
all-object/all-Hom evaluation and its same fully faithful preimage. -/
def indexedCandidateContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
    indexedCandidateCoefficientFunctor P Q same T b ⋙
        indexedCandidateContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ≅
      indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
        indexedCandidateCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
  let E₀ := indexedCandidateEvaluation (R := R) P Q same T
  let E₁ := indexedCandidateEvaluation (R := S) P Q same T
  let E₂ := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  let E₃ := indexedCandidateEvaluation (R := S) Cctx Q same (TCctx A)
  let F := indexedCandidateCoefficientFunctor P Q same T b
  let G := indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let H := indexedCandidateContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let J := indexedCandidateCoefficientFunctor Cctx Q same (TCctx A) b
  let f := indexedSemanticCoefficientFunctor P Q same T b
  let g := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let h := indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let j := indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b
  exact EvaluationSquare.reflectIso E₃
    (indexedCandidateEvaluationFullyFaithful (R := S) Cctx Q same (TCctx A))
    (EvaluationSquare.imageIso E₀ E₁ E₂ E₃ F G H J f g h j
      (indexedCandidateCoefficientEvaluationIso P Q same T b)
      (indexedCandidateContextEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedCandidateContextEvaluationIso (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedCandidateCoefficientEvaluationIso Cctx Q same (TCctx A) b)
      (indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b))

/-- The same proved native coefficient/context square on every original
heterogeneous arithmetic word, transported through the existing
all-object/all-Hom evaluation and its same fully faithful preimage. -/
def indexedSyntaxContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
    indexedDiagramSyntaxCoefficientFunctor P Q same T b ⋙
        indexedContextSyntaxFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ≅
      indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
        indexedDiagramSyntaxCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
  let E₀ := indexedDiagramEvaluation (R := R) P Q same T
  let E₁ := indexedDiagramEvaluation (R := S) P Q same T
  let E₂ := indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)
  let E₃ := indexedDiagramEvaluation (R := S) Cctx Q same (TCctx A)
  let F := indexedDiagramSyntaxCoefficientFunctor P Q same T b
  let G := indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let H := indexedContextSyntaxFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let J := indexedDiagramSyntaxCoefficientFunctor Cctx Q same (TCctx A) b
  let f := indexedSemanticCoefficientFunctor P Q same T b
  let g := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let h := indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let j := indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b
  exact EvaluationSquare.reflectIso E₃
    (indexedDiagramEvaluationFullyFaithful (R := S) Cctx Q same (TCctx A))
    (EvaluationSquare.imageIso E₀ E₁ E₂ E₃ F G H J f g h j
      (indexedDiagramNativeCoefficientEvaluationIso P Q same T b)
      (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedContextNativeEvaluationIso (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedDiagramNativeCoefficientEvaluationIso Cctx Q same (TCctx A) b)
      (indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory

/-- Ordinary naturality conjugation at original object identifications.
The context application below uses its already constructed whole native
functor and its already proved actual-tree evaluation naturality. -/
private theorem contextQuotedConjugation
    {S T N M : Type*} [Category S] [Category T] [Category N] [Category M]
    (F : S ⥤ T) (ES : S ⥤ N) (ET : T ⥤ M) (C : N ⥤ M)
    (η : F ⋙ ET ≅ ES ⋙ C) {x y : S} {D E : N}
    (source : ES.obj x ≅ D) (target : ES.obj y ≅ E) (w : x ⟶ y) :
    Iso.homCongr (η.app x ≪≫ C.mapIso source) (η.app y ≪≫ C.mapIso target)
        (ET.map (F.map w)) =
      C.map (Iso.homCongr source target (ES.map w)) := by
  have natural : Iso.homCongr (η.app x) (η.app y) (ET.map (F.map w)) =
      C.map (ES.map w) := by
    change η.inv.app x ≫ (F ⋙ ET).map w ≫ η.hom.app y = (ES ⋙ C).map w
    rw [η.hom.naturality w, ← Category.assoc, η.inv_hom_id_app, Category.id_comp]
  calc
    _ = Iso.homCongr (C.mapIso source) (C.mapIso target)
        (Iso.homCongr (η.app x) (η.app y) (ET.map (F.map w))) :=
      Iso.homCongr_trans _ _ _ _ _
    _ = Iso.homCongr (C.mapIso source) (C.mapIso target) (C.map (ES.map w)) :=
      congrArg (Iso.homCongr (C.mapIso source) (C.mapIso target)) natural
    _ = _ := (C.map_homCongr source target (ES.map w)).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Identify evaluation of the actual substituted original quote with the
actual context object using the same proved evaluation naturality. -/
def indexedContextQuoteBridge (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)).obj
        ((indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D))) ≅
      (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj D := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).app (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D)) ≪≫
    (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).mapIso
      (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))

/-- Read a whole native comparison from the actual context-substituted word
at the same original quote endpoints. Every source/target inverse is retained. -/
def indexedContextQuotedNativeHom (A : IndexedContextInput P Q same T U)
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶ indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E)) →
      ((indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj D ⟶ (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj E) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro w
  exact Iso.homCongr (indexedContextQuoteBridge (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D) (indexedContextQuoteBridge (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E)
    ((indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)).map
      ((indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).map w))

/-- The actual substituted word recovers precisely the full native context
image of the same original all-Hom evaluation, for every original word. -/
theorem indexedContextQuotedNativeHom_evaluation (A : IndexedContextInput P Q same T U)
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ (w : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶ indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E)),
      indexedContextQuotedNativeHom (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D E w =
        (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).map (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro w
  exact contextQuotedConjugation
    (indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedDiagramEvaluation (R := R) P Q same T)
    (indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A))
    (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)
    (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
    (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T E)) w

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
