import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemePresented

/-! # All original matrix comparisons on the arithmetic scheme charts

## Implementation notes

Use the actual comparison on the independent endpoint, so that the
matrix triangle is stated directly in the original vocabulary.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  FinitePolynomialConditionalAffine PolynomialIndexedMatrixComparisons

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R S] [IsScalarTower k R S]
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (compile (L i))
    (originalVertexFromShape (fun j => compile (L j)) Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) (fun j => compile (L j)) Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

local notation "fixed" => fixedAtTest (S := S) a
local notation "V" => PolynomialEvaluationChart.valueLocus equations units S

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) (fun j => compile (L j)) Q same (index L T)
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S)
      (fun j => compile (L j)) Q same (index L T) edge side) (fixedAtTest (S := S) a)},
      (x ⟶ y) →
    originalValue (S := S) (fun j => compile (L j)) Q same (index L T) edge side a polynomials x =
      originalValue (S := S) (fun j => compile (L j)) Q same (index L T) edge side a polynomials y)

local notation "ev" => polynomialOriginalEvaluation (S := S) P₀ Q same T₀ edge side a
  polynomials invariant

/-- Every arrow of the scheme groupoid corresponds to a complete matrix
family on the original diagrams, with the actual endpoint triangle.
No extra identification is chosen in passing to the independent models. -/
def schemeMatrices :=
  letI := G
  letI := G₀
  presentedMatrices T edge side fixed (indexedModels L T)
    ((schemeEndpoint L T edge side fixed).inverse ⋙ ev) V
    (schemeGroupoid (S := S) L T edge side a polynomials equations units invariant)

end SHIGURE.ConstrainedChanges.DiagramLaws
