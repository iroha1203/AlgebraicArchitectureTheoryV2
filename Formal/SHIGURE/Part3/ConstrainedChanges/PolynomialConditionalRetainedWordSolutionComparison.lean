import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedWordSolution

/-! # The comparison on (8.1) after an actual context restriction

## Implementation notes

The endpoint leg is the original restriction of the admitted records.
Evaluation at the target uses the equivalence of Theorem 8.6
with the same restricted declaration family.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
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

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins

variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    {l : I} (Z : IndependentLawfulObjects (P := P) T l) (v : S.Vertex)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "res" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "F" => originalEndpointAt J decl v
local notation "F₁" => originalEndpointAt K smallDecl v
local notation "a" => vertexRealization (same := same) Z v
local notation "b" => vertexRealization (P := Qctx) (same := same) (smLaw l Z) v
local notation "marked" => SupportedVertexEndpoint J decl Z v
variable (support : IndexedEndpointQuotientSupport P S same J U A l v)

open CategoryTheory.Limits

local notation "src" => supportedEndpointForget J decl Z v
local notation "dst" => retainedEndpointFunctor U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A decl Z v support
local notation "read" => retainedEndpointFunctor_record U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl Z v support
local notation "e" => framedSyntaxEquivalence J decl
local notation "e₁" => framedSyntaxEquivalence K smallDecl
local notation "words" => CategoricalPullback (CategoryTheory.Equivalence.functor e)
    (src ⋙ CategoricalPullback.π₁ _ _)
local notation "cut" => restrictedSyntax U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A decl
local notation "q" => restrictedSyntaxSquare U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A decl
local notation "π" => CategoricalPullback.π₂ (CategoryTheory.Equivalence.functor e)
    (src ⋙ CategoricalPullback.π₁ _ _)

variable {E E' : Type*} (r : E → E') (V : Set E) (V' : Set E')
    (keep : ∀ x, x ∈ V → r x ∈ V')
local notation "value" => Discrete.functor (fun x : E => Discrete.mk (r x))
local notation "witness" => Discrete.functor (fun x : V => Discrete.mk
  (Subtype.mk (r (Subtype.val x)) (keep (Subtype.val x) (Subtype.property x)) : V'))

/-- Corollary 8.9. Compare the actual syntax restriction followed
by recovery with restriction of the independent solution. -/
def retainedWordSolutionComparison :
    letI := G
    letI := H
    ∀ (ev : EndpointFiber F a ⥤ Discrete E) (ev' : EndpointFiber F₁ b ⥤ Discrete E')
      (h : dst ⋙ ev' ≅ (src ⋙ ev) ⋙ value),
      retainedWordSolution U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport J A decl Z v support r V V' keep ev ev' h ⋙
        (evaluatedRecoveryOver e₁ F₁ b ev' V').val.functor ≅
      (pullbackMap (π ⋙ dst) value witness (Functor.isoWhiskerLeft π h) (Iso.refl _) :
        EvaluatedFiber (P := words) (π ⋙ src ⋙ ev) V ⥤ EvaluatedFiber ev' V') := by
  letI := G
  letI := H
  intro ev ev' h
  exact restrictedWordSolutionComparison (A := marked) e src e₁ cut res q dst read
    ev ev' r V V' keep h

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
