import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedWordSolutionComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalStrictVertexPresentation

/-! # Strict display of the restricted solution comparison

## Implementation notes

Apply the same two-stage strict display at the target to both
routes. This acts on the full comparison in the evaluated fiber,
including the original identification-dependent evaluation.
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
    {l : I} (Z : IndependentLawfulObjects (P := P) T l) (edge : S.Edge) (side : EndpointChoice)
local notation "v" => markedIndexedEndpointVertex edge side

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "F" => originalEndpointAt J decl v
local notation "F₁" => originalEndpointAt K smallDecl v
local notation "a" => vertexRealization (same := same) Z v
local notation "b" => vertexRealization (P := Qctx) (same := same) (smLaw l Z) v
variable (support : IndexedEndpointQuotientSupport P S same J U A l (markedIndexedEndpointVertex edge side))

open CategoryTheory.Limits

local notation "src" => supportedEndpointForget J decl Z v
local notation "dst" => retainedEndpointFunctor U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A decl Z v support
local notation "e" => framedSyntaxEquivalence J decl
local notation "e₁" => framedSyntaxEquivalence K smallDecl
local notation "words" => CategoricalPullback (CategoryTheory.Equivalence.functor e)
    (src ⋙ CategoricalPullback.π₁ _ _)
local notation "π" => CategoricalPullback.π₂ (CategoryTheory.Equivalence.functor e)
    (src ⋙ CategoricalPullback.π₁ _ _)

variable {E E' : Type*} (r : E → E') (V : Set E) (V' : Set E')
    (keep : ∀ x, x ∈ V → r x ∈ V')
local notation "value" => Discrete.functor (fun x : E => Discrete.mk (r x))
local notation "witness" => Discrete.functor (fun x : V => Discrete.mk
  (Subtype.mk (r (Subtype.val x)) (keep (Subtype.val x) (Subtype.property x)) : V'))

/-- Corollary 8.9. Each route displays the same restricted solution
with the selected endpoint fixed literally. -/
def retainedWordStrictComparison :
    letI := G
    letI := H
    ∀ (ev : EndpointFiber F a ⥤ Discrete E) (ev' : EndpointFiber F₁ b ⥤ Discrete E')
      (h : dst ⋙ ev' ≅ (src ⋙ ev) ⋙ value),
      (retainedWordSolution U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport J A decl Z v support r V V' keep ev ev' h ⋙
        (evaluatedRecoveryOver e₁ F₁ b ev' V').val.functor) ⋙
        (strictVertexSolutions K smallDecl edge side b ev' V').inverse ≅
      (pullbackMap (π ⋙ dst) value witness (Functor.isoWhiskerLeft π h) (Iso.refl _) :
        EvaluatedFiber (P := words) (π ⋙ src ⋙ ev) V ⥤ EvaluatedFiber ev' V') ⋙
        (strictVertexSolutions K smallDecl edge side b ev' V').inverse := by
  letI := G
  letI := H
  intro ev ev' h
  exact Functor.isoWhiskerRight (retainedWordSolutionComparison U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport J A decl Z v support r V V' keep ev ev' h)
    (strictVertexSolutions K smallDecl edge side b ev' V').inverse

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
