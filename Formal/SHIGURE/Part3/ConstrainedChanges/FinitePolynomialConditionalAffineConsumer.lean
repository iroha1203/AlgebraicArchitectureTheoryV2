import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAbsolutePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointPolynomialEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # The original whole conditional fiber and its finite affine components

Every original translation index and every external theory isomorphism labels
its component chart. Original whole native comparisons remain the full Hom
sets of Construction 8.8; no comparison is chosen or discarded. The object
correspondence is generated from the proved chart point equivalences and the
same original single realization a_R extended by the owning coefficient map.
-/

universe u e

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- The selected common-shape vertex is the actual original edge endpoint. -/
def selectedVertex : Q.Vertex := match side with
  | .source => edge.1
  | .target => edge.2.1

/-- The fixed realization at S is the same original whole native coefficient
image of a_R; no family of unrelated fixed points is supplied. -/
def fixedAtTest : ModelGroupoid (TotalCategory (polynomialTotalSemantics S)) :=
  ⟨extendedFixed (S := S) a.of⟩

/-- The entire original coordinate tuple retains its original translation
index, external theory isomorphism, coefficient point and both matrices. -/
abbrev ChartPoint :=
  Σ i : I, AllTheoryAbsolutePoint (R := R) (S := S) (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of

/-- Use the specified shape equality of Definition 8.5 to identify either endpoint on the common
shape with its original vertex model. -/
private theorem totalAtShape_original {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P S) (v : Q.Vertex) :
    totalAtShape P Q same D v =
      diagramTotalModel D (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v) := by
  cases same
  rfl

/-- The actual endpoint readout and each component chart refer to exactly
the same original vertex and native model. Equality elimination only changes
the common shape index, without replacing any source structure. -/
theorem endpointObjectFormula (D : IndexedSemanticDiagram P (R := S)) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ((FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).obj D).of =
      diagramTotalModel D.2
        (originalVertexFromShape P Q same D.1 (selectedVertex Q edge side)) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  cases side with
  | source =>
      change totalAtShape (P D.1) Q (same D.1) D.2 edge.1 = _
      exact totalAtShape_original (P D.1) Q (same D.1) D.2 edge.1
  | target =>
      change totalAtShape (P D.1) Q (same D.1) D.2 edge.2.1 = _
      exact totalAtShape_original (P D.1) Q (same D.1) D.2 edge.2.1

/-- All generated component chart points recover precisely the independent
original fixed-endpoint objects, including every original external theory
identification. Source and target matching are derived internally. -/
def chartEndpointObjectEquiv :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ChartPoint (R := R) (S := S) P Q same edge side a ≃
      EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
        (fixedAtTest (S := S) a) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let F := FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
  let fixed := fixedAtTest (S := S) a
  let components := Equiv.sigmaCongrRight (fun i =>
    allTheoryPointEquiv (R := R) (S := S) (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of)
  let align := Equiv.sigmaCongrRight (fun i => Equiv.sigmaCongrRight (fun D =>
    (Iso.isoCongrLeft (Y := fixed.of)
      (eqToIso (endpointObjectFormula (S := S) P Q same T edge side ⟨i,D⟩))).symm))
  let flatten := (Equiv.sigmaAssoc (fun i (D : SemanticDiagram (P i) S) =>
    ((F.obj ⟨i,D⟩).of ≅ fixed.of))).symm
  let original := (wholeEndpointTheoryEquiv (R := S) P Q same T edge side fixed).trans
    (Equiv.sigmaCongrRight (fun D =>
      (endpointIsoByTheoryEquiv (F.obj D).of fixed.of).symm))
  exact components.trans (align.trans (flatten.trans original.symm))

/-- Chart comparisons are exactly all comparisons of the original endpoint
fiber. The only change is the proved coordinate presentation of the objects. -/
abbrev ChartGroupoid :=
  letI := indexedSemanticGroupoid (R := S) P Q same T
  InducedCategory
    (EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a))
    (chartEndpointObjectEquiv (S := S) P Q same T edge side a)

/-- The actual coordinate presentation is fully faithful on all original
Homs and essentially surjective by the constructed whole object equivalence. -/
def chartEndpointEquivalence :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ChartGroupoid (S := S) P Q same T edge side a ≌
      EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
        (fixedAtTest (S := S) a) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let coordinate := chartEndpointObjectEquiv (S := S) P Q same T edge side a
  let F := inducedFunctor coordinate
  let full := fullyFaithfulInducedFunctor coordinate
  letI : F.IsEquivalence :=
    { full := full.full
      faithful := full.faithful
      essSurj := ⟨fun x => ⟨coordinate.symm x,⟨eqToIso (coordinate.apply_symm_apply x)⟩⟩⟩ }
  exact F.asEquivalence

/-- The written identification equation is the entire comparison predicate;
every original whole native comparison satisfying it is retained. -/
def chartComparisonEquiv :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (x y : ChartGroupoid (S := S) P Q same T edge side a) →
    (x ⟶ y) ≃
      {γ : (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).fst ⟶
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).fst //
        (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).map γ ≫
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).iso.hom =
            (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).iso.hom} := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x y
  exact {
    toFun := fun h => ⟨h.hom.fst,endpointFiber_hom_condition _ _ h.hom⟩
    invFun := fun γ => InducedCategory.homMk (endpointFiberHom _ _ γ.val γ.property)
    left_inv := fun h => by
      apply InducedCategory.Hom.ext
      apply CategoricalPullback.hom_ext
      · rfl
      · exact Subsingleton.elim _ _
    right_inv := fun γ => Subtype.ext rfl }

variable {E : Type e}
  (evaluation :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a) ⥤ Discrete E)
  (V : Set E)

/-- The same original evaluation and subset in Equation (8.1) are applied
to the generated chart presentation. No endpoint equivalence or formula is
accepted as a caller premise; the all-object/all-Hom equivalence is constructed. -/
def conditionalEquivalence :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    EvaluatedFiber (P := ChartGroupoid (S := S) P Q same T edge side a)
      ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙ evaluation) V ≌
      FinitePolynomialConditional.Solutions (R := S) P Q same T edge side
        (fixedAtTest (S := S) a) evaluation V := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact evaluatedPresentation
    (chartEndpointEquivalence (S := S) P Q same T edge side a) evaluation V

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  PolynomialIndexedMatrixComparisons

/-- Extraction and its formula are checked on abstract function variables,
before substituting a tensor chart, dependent object sum or native category. -/
private def inverseReadout {X Y Z : Type*} (coordinate : X ≃ Y) (value : X → Z) : Y → Z :=
  fun y => value (coordinate.symm y)

/-- The inverse law of a coordinate equivalence recovers the polynomial value on a chart point in
the affine construction after Corollary 8.9. -/
private theorem inverseReadout_formula {X Y Z : Type*}
    (coordinate : X ≃ Y) (value : X → Z) (x : X) :
    inverseReadout coordinate value (coordinate x) = value x :=
  congrArg value (coordinate.symm_apply_apply x)

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- These are precisely the original prescribed rank correspondences of
Definition 8.5, not rank equations inferred from endpoint isomorphisms. -/
private abbrev originalRanks :=
  original_rank_comparison (R := S) (P := P) (Q := Q) (same := same)
    (T := T.theory) T.rank_map

/-- Full vertex GL matrices, all original index arrows, and every original
primitive/shared/fixed/parameter equation. No matrix family is selected. -/
abbrev OriginalMatrixComparison (D E : IndexedSemanticDiagram P (R := S)) :=
  MatrixComparison T.theory.toTheoryIndex (T.nativeData (R := S))
    (originalRanks (S := S) P Q same T) D E

/-- The owning full-GL correspondence is applied to the same independent
original objects and native groupoid used by the conditional fiber. -/
def nativeMatrixEquiv :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (D E : IndexedSemanticDiagram P (R := S)) →
      (D ⟶ E) ≃ OriginalMatrixComparison (S := S) P Q same T D E := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro D E
  exact (matrixNativeHomEquiv T.theory.toTheoryIndex (T.nativeData (R := S))
    (originalRanks (S := S) P Q same T) D E).symm

/-- All coordinate comparisons are exactly all original full-GL families
whose native extension satisfies the original external-alpha equation. -/
def chartMatrixComparisonEquiv :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (x y : ChartGroupoid (S := S) P Q same T edge side a) →
    (x ⟶ y) ≃
      {M : OriginalMatrixComparison (S := S) P Q same T
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).fst
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).fst //
        (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).map M.toNative ≫
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).iso.hom =
            (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).iso.hom} := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x y
  let e := nativeMatrixEquiv (S := S) P Q same T
    (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).fst
    (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).fst
  exact (chartComparisonEquiv (S := S) P Q same T edge side a x y).trans
    (e.subtypeEquiv (fun γ => by
      have recovery := e.symm_apply_apply γ
      change MatrixComparison.toNative (e γ) = γ at recovery
      rw [recovery]))

/-- The polynomial case retains one polynomial family for every original
translation and external theory component. Coefficients belong to the same
original tensor chart ring; no descent of the fixed realization is assumed. -/
abbrev ComponentPolynomial (i : I)
    (τ : diagramPolynomialTheory (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) :=
  FinitePolynomialEndpointEvaluation.CoordinatePolynomial (R := R) (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side))
    (theoryFixedModel (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).1

variable {q : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)

/-- Evaluation reads the exact coefficient point and both endpoint matrices
of the same generated tuple. This is the stated polynomial-evaluation scope. -/
def chartValue (x : ChartPoint (R := R) (S := S) P Q same edge side a) : Fin q → S := by
  rcases x with ⟨i,τ,f,z⟩
  letI : Algebra (BaseRing (R := R) (P i)) S := f.toRingHom.toAlgebra
  exact fun j => MvPolynomial.aeval z.val (polynomials i τ j)

/-- On the independent original fiber, evaluation extracts its original
coefficient point, theory component, and actual native hom/inverse entries
using the already proved object inverse; it is defined on every object. -/
def originalValue :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a) → (Fin q → S) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact inverseReadout (chartEndpointObjectEquiv (S := S) P Q same T edge side a)
    (chartValue (S := S) P Q same edge side a polynomials)

/-- The original evaluation has the asserted polynomial formula on the
same coordinates. This identity is derived from the whole object round trip. -/
theorem originalValue_formula (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    originalValue (S := S) P Q same T edge side a polynomials
      (chartEndpointObjectEquiv (S := S) P Q same T edge side a x) =
        chartValue (S := S) P Q same edge side a polynomials x := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact inverseReadout_formula (chartEndpointObjectEquiv (S := S) P Q same T edge side a)
    (chartValue (S := S) P Q same edge side a polynomials) x

/- This is the comparison-invariance assumption stated for evaluation in
Construction 8.8. It quantifies over all independent original comparisons. -/
variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

/-- The original evaluation functor is constructed from the actual native
coordinate extraction and the stated all-comparison invariance assumption. -/
def polynomialOriginalEvaluation :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a) ⥤ Discrete (Fin q → S) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact {
    obj := fun x => Discrete.mk (originalValue (S := S) P Q same T edge side a polynomials x)
    map := fun γ => eqToHom (congrArg Discrete.mk (invariant γ)) }

include invariant in
/-- The full-GL arrow classification is consumed by evaluation: every GL
family with the original alpha equation preserves the same coordinate values. -/
theorem matrix_evaluation_invariant :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (x y : ChartGroupoid (S := S) P Q same T edge side a) →
    (M : OriginalMatrixComparison (S := S) P Q same T
      (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).fst
      (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).fst) →
    ((FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).map M.toNative ≫
      (chartEndpointObjectEquiv (S := S) P Q same T edge side a y).iso.hom =
        (chartEndpointObjectEquiv (S := S) P Q same T edge side a x).iso.hom) →
    chartValue (S := S) P Q same edge side a polynomials x =
      chartValue (S := S) P Q same edge side a polynomials y := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x y M h
  let γ := (chartMatrixComparisonEquiv (S := S) P Q same T edge side a x y).symm ⟨M,h⟩
  have eq := invariant ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor.map γ)
  exact (originalValue_formula (S := S) P Q same T edge side a polynomials x).symm.trans
    (eq.trans (originalValue_formula (S := S) P Q same T edge side a polynomials y))

/-- Equation (8.1) for the original polynomial evaluation is presented by
the same coordinate groupoid with its full original all-GL comparisons. -/
def polynomialConditionalEquivalence (V : Set (Fin q → S)) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (Good ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
      polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant) V).FullSubcategory ≌
    FinitePolynomialConditional.Solutions (R := S) P Q same T edge side
      (fixedAtTest (S := S) a)
      (polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant) V := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (evaluatedFullSubcategoryEquivalence _ V).trans
    (conditionalEquivalence (S := S) P Q same T edge side a
      (polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant) V)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
