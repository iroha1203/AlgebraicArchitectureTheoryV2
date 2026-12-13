import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeSolutions

/-! # Reading the fixed identification and vertex Laws from relative scheme points

## Implementation notes

Use the point map on both matrices before applying the objectwise
bijection. No change of representative occurs in this direction.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  FinitePolynomialConditionalAffine

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀
local notation "F₀" => FinitePolynomialConditional.endpoint (R := S) P₀ Q same T₀ edge side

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
local notation "read" => chartEndpointObjectEquiv (S := S) P₀ Q same T₀ edge side a
local notation "value" => chartValue (S := S) P₀ Q same edge side a polynomials
local notation "pts" => FiniteConditionalSchemePoint (S := S) P₀ Q same edge side a
  polynomials equations units
local notation "tuple" => finiteConditionalSchemePointEquiv (S := S) P₀ Q same edge side a
  polynomials equations units
local notation "coords" => finiteConditionalPointEquiv (S := S) P₀ Q same edge side a
  polynomials equations units

/-- The first projection reads the original diagram together with its
actual fixed identification from the two matrices of the chart. -/
def schemeSolutions_record :=
  letI := G
  letI := G₀
  fun (ev : EndpointFiber F₀ fixed ⥤ Discrete (Fin q → S))
      (formula : ∀ x, (ev.obj (read x)).as = value x) (p : pts) =>
    evaluatedPoint_record (schemeEndpoint L T edge side fixed)
      (schemeEndpoint_bijective L T edge side fixed) ev
      V
      (schemeSolutionEquiv (S := S) P₀ Q same T₀ edge side a polynomials equations units ev formula)
      p (read (Subtype.val (coords (tuple p))))
      (schemeSolution_record (S := S) P₀ Q same T₀ edge side a polynomials equations units
        ev formula p)

/-- The affine point alone forces every original Definition 6.1 Law on
the independent vertex models, even before assuming comparison invariance. -/
theorem schemePoint_holds (p : pts) :
    letI := G₀
    let D := (read (Subtype.val (coords (tuple p)))).fst
    (L D.1).Holds ((L D.1).forget D.2) := by
  letI := G₀
  let D := (read (Subtype.val (coords (tuple p)))).fst
  exact (L D.1).forget_holds D.2

end SHIGURE.ConstrainedChanges.DiagramLaws
