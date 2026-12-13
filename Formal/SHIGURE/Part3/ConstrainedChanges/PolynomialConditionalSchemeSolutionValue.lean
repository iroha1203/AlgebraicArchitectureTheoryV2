import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeSolutionEquiv

/-! # Recovering the entire allowed value from a chart point

## Implementation notes

The inverse coordinate of a unit introduces no second choice
of membership witness. Read the value on the original fixed pair.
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
local notation "schemePts" => FiniteConditionalSchemePoint (S := S) P Q same edge side a
  polynomials equations units
local notation "tuple" => finiteConditionalSchemePointEquiv (S := S) P Q same edge side a
  polynomials equations units
local notation "coords" => finiteConditionalPointEquiv (S := S) P Q same edge side a
  polynomials equations units
local notation "recover" => schemeSolutionEquiv (S := S) P Q same T edge side a
  polynomials equations units

/-- Corollary 8.9. For any observation with the chart formula,
the recovered witness has the prescribed polynomial value. -/
theorem schemeSolution_value :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete (Fin q → S))
      (formula : ∀ x, (ev.obj (read x)).as = value x) (p : schemePts),
      (recover ev formula p).snd.as.val = value (Subtype.val (coords (tuple p))) := by
  letI := G
  intro ev formula p
  exact formula (coords (tuple p)).val

/-- A fixed record occurs at a unique scheme point exactly when
its actual observation satisfies the equations and unit tests. -/
theorem schemeSolution_existsUnique :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete (Fin q → S))
      (formula : ∀ x, (ev.obj (read x)).as = value x) (b : EndpointFiber F fixed),
      (∃! p : schemePts, (recover ev formula p).fst = b) ↔ (ev.obj b).as ∈ V := by
  letI := G
  intro ev formula b
  let e := recover ev formula
  let j := solutionObjectEquiv ev V
  constructor
  · rintro ⟨p, rfl, _⟩
    exact (j.symm (e p)).property
  · intro h
    refine ⟨e.symm (j ⟨b, h⟩), ?_, ?_⟩
    · change (e (e.symm _)).fst = b
      rw [Equiv.apply_symm_apply]
      rfl
    · intro p hp
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply j.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext hp

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
