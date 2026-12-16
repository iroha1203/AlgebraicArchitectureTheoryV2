import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCoordinate

/-!
# Theorem 12.2 on the conditional fiber of Corollary 8.9

The lift is an original endpoint object satisfying the polynomial value
tests. Its reduction is tested in marked coordinates, using the original
coefficient operation before forgetting the basis.
-/

universe u
noncomputable section
namespace SHIGURE.ConditionalLift
open ConstrainedChanges ConstrainedChanges.FinitePolynomialConditionalAffine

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

variable {U : Type u} [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]
  (π : S →ₐ[R] U)

/-- The set of lifts of an admissible object with the same marked reduction. -/
abbrev Strict (y : Admissible P Q same T edge side a polynomials equations units U) :=
  {x : Admissible P Q same T edge side a polynomials equations units S //
    chartCoefficientPoint P Q same edge side a π
      (coordinates P Q same T edge side a polynomials equations units x) =
      coordinates P Q same T edge side a polynomials equations units y}

/-- A chart point already includes the inverse entries required by the value conditions. -/
def totalLifts (f : ComponentPoint P Q same edge side a polynomials equations units U) :
    {x // mapComponent P Q same edge side a polynomials equations units π x = f} ≃
      Strict P Q same T edge side a polynomials equations units π
        (represented P Q same T edge side a polynomials equations units f) :=
  readFiber (represented P Q same T edge side a polynomials equations units)
    (represented P Q same T edge side a polynomials equations units)
    (mapComponent P Q same edge side a polynomials equations units π)
    (fun x => chartCoefficientPoint P Q same edge side a π
      (coordinates P Q same T edge side a polynomials equations units x))
    (coordinates P Q same T edge side a polynomials equations units)
    (coordinates_injective P Q same T edge side a polynomials equations units)
    (coordinates_natural P Q same T edge side a polynomials equations units π) f

variable (i : I)
  (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base)
  (f : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
    →ₐ[R] U)

/-- The lifts of an object over any component are exactly the lifts in the
single affine algebra attached to its translation and theory comparison. -/
def endpointLifts :
    {g : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
        →ₐ[R] S // π.comp g = f} ≃
      Strict P Q same T edge side a polynomials equations units π
        (represented P Q same T edge side a polynomials equations units ⟨i, τ, f⟩) :=
  (componentFiber P Q same edge side a polynomials equations units π i τ f).trans
    (totalLifts P Q same T edge side a polynomials equations units π ⟨i, τ, f⟩)

/-- Formula (12.1) over the fixed base, with both candidate and identification varying. -/
theorem endpointZero (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) :
    Cotangent.specifiedExt (CommAlgCat.of R
      (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing)
      f π hp = 0 ↔
    Nonempty (Strict P Q same T edge side a polynomials equations units π
      (represented P Q same T edge side a polynomials equations units ⟨i, τ, f⟩)) := by
  rw [Cotangent.specifiedExt_zero_iff _ _ _ _ h]
  let e := endpointLifts P Q same T edge side a polynomials equations units π i τ f
  exact ⟨fun ⟨g, hg⟩ => ⟨e ⟨g, hg⟩⟩, fun ⟨x⟩ =>
    ⟨(e.symm x).val, (e.symm x).property⟩⟩

end SHIGURE.ConditionalLift
