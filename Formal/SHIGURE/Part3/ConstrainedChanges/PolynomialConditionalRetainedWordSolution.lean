import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointWord

/-! # The supported context square for actual evaluated words

## Implementation notes

The change of the evaluation and its allowed subset is prescribed
on the original fixed records. Use its comparison even when the
evaluation depends on the original identification.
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
local notation "readTarget" => candidateEndpointComparison e₁ F₁ b

variable {E E' : Type*} (r : E → E') (V : Set E) (V' : Set E')
    (keep : ∀ x, x ∈ V → r x ∈ V')
local notation "value" => Discrete.functor (fun x : E => Discrete.mk (r x))

/-- Corollary 8.9. The map on the presented solutions uses the
restricted word, its fixed identification and the image of the value. -/
def retainedWordSolution :
    letI := G
    letI := H
    ∀ (ev : EndpointFiber F a ⥤ Discrete E) (ev' : EndpointFiber F₁ b ⥤ Discrete E'),
    (dst ⋙ ev' ≅ (src ⋙ ev) ⋙ value) →
      EvaluatedFiber (P := words) (π ⋙ src ⋙ ev) V ⥤ EvaluatedFiber (readTarget ⋙ ev') V' := by
  letI := G
  letI := H
  intro ev ev' natural
  exact restrictedWordSolution (A := marked) e src e₁ cut res q dst read ev ev' r V V' keep natural

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
