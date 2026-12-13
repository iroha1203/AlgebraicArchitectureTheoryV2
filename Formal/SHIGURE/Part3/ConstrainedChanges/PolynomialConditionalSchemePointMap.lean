import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineSchemePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineChartCoefficient

/-! # Coefficient change on finite conditional scheme points

## Implementation notes

For the affine charts after Corollary 8.9, precomposition acts on the
relative spectrum morphism in each component. Defining this action by
transport through the coordinate equivalence would leave its agreement
with geometric precomposition to be checked separately.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra R U]
  {I : Type u} (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

/-- The test-algebra action on the affine components after Corollary 8.9
retains the translation and the external theory identification. -/
def schemePointMap (b : S →ₐ[R] U)
    (p : FiniteConditionalSchemePoint (S := S) P Q same edge side a polynomials equations units) :
    FiniteConditionalSchemePoint (S := U) P Q same edge side a polynomials equations units :=
  ⟨p.1, p.2.1, specOverMap b ≫ p.2.2⟩

/-- Read the original candidate point and both matrices of the fixed
identification from the finite equation and unit chart of Corollary 8.9. -/
def schemeCoordinate
    (p : FiniteConditionalSchemePoint (S := S) P Q same edge side a polynomials equations units) :
    ChartPoint (R := R) (S := S) P Q same edge side a :=
  (finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units
    (finiteConditionalSchemePointEquiv (S := S) P Q same edge side a polynomials equations units p)).val

/-- Naturality of `schemeCoordinate` for Corollary 8.9. Every test-algebra
map acts on the recovered coordinates by the original chart action. -/
theorem schemeCoordinate_map (b : S →ₐ[R] U)
    (p : FiniteConditionalSchemePoint (S := S) P Q same edge side a polynomials equations units) :
    schemeCoordinate (S := U) P Q same edge side a polynomials equations units
      (schemePointMap P Q same edge side a polynomials equations units b p) =
    chartCoefficientPoint P Q same edge side a b
      (schemeCoordinate (S := S) P Q same edge side a polynomials equations units p) := by
  rcases p with ⟨i, τ, p⟩
  let C := componentConditionalChart P Q same edge side a polynomials equations units i τ
  change (finiteConditionalPointEquiv (S := U) P Q same edge side a polynomials equations units
    ⟨i, τ, C.affineSchemePointEquiv (specOverMap b ≫ p)⟩).val =
      chartCoefficientPoint P Q same edge side a b
        (finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units
          ⟨i, τ, C.affineSchemePointEquiv p⟩).val
  rewrite [C.affineSchemePointEquiv_precomp b p]
  cases C.affineSchemePointEquiv p
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
