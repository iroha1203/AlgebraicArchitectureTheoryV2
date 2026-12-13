import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineSchemePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiniteTupleSolutionEquiv

/-! # All conditional records from actual relative spectrum points

## Implementation notes

Each component is indexed by the original translation and the
external theory identification. The bijection reads arbitrary
fixed-endpoint observations satisfying the chart formula.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "fixed" => fixedAtTest (S := S) a
local notation "V" => PolynomialEvaluationChart.valueLocus equations units S
local notation "read" => chartEndpointObjectEquiv (S := S) P Q same T edge side a
local notation "value" => chartValue (S := S) P Q same edge side a polynomials
local notation "sol" => FinitePolynomialConditional.Solutions (R := S) P Q same T edge side fixed
local notation "schemePts" => FiniteConditionalSchemePoint (S := S) P Q same edge side a
  polynomials equations units
local notation "tuple" => finiteConditionalSchemePointEquiv (S := S) P Q same edge side a
  polynomials equations units
local notation "coords" => finiteConditionalPointEquiv (S := S) P Q same edge side a
  polynomials equations units

/-- Corollary 8.9, basis-preserving presentation. Both object
round trips are literal, including the inverse variables. -/
def schemeSolutionEquiv :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete (Fin q → S)),
      (∀ x, (ev.obj (read x)).as = value x) → schemePts ≃ sol ev V := by
  letI := G
  intro ev formula
  exact (tuple).trans (finiteTupleSolutionEquiv (S := S) P Q same T edge side a
    polynomials equations units ev formula)

/-- Reading the point recovers the same diagram and fixed
identification obtained from both matrices of the endpoint chart. -/
theorem schemeSolution_record :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete (Fin q → S))
      (formula : ∀ x, (ev.obj (read x)).as = value x) (p : schemePts),
      (schemeSolutionEquiv (S := S) P Q same T edge side a polynomials equations units ev formula p).fst =
        read (Subtype.val (coords (tuple p))) := by
  letI := G
  intro ev formula p
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
