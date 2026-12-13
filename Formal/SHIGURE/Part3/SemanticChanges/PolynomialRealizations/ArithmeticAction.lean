import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticBasis
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticRestrictedComparisons
import Mathlib.CategoryTheory.Groupoid

/-! # All comparisons between changes satisfying Chapter 6 Laws -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)
  (S : Type u) [CommRing S] [Algebra R S]

/-- The object of the original right action underlying a change with Laws. -/
def arithmeticActionObject (p : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S) :
    MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁)
      (D := D.baseChange (algebraMap R S)) := ⟨p.val⟩

/-- The same object with all native linear comparisons as arrows. -/
def arithmeticBasedObject (p : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S) :
    BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁)
      (D := D.baseChange (algebraMap R S)) := ⟨p.val⟩

/-- Proposition 7.9(2) for the full subgroupoids, including singular changes. -/
def arithmeticActionEquivalence :
    InducedCategory _ (arithmeticActionObject E₀ E₁ d₀ d₁ D L₀ L₁ S) ≌
      InducedCategory _ (arithmeticBasedObject E₀ E₁ d₀ d₁ D L₀ L₁ S) :=
  restrictComparisonEquivalence movingBasisActionFunctor
    (arithmeticActionObject E₀ E₁ d₀ d₁ D L₀ L₁ S) movingBasisActionFullyFaithful

/-- The action arrows use exactly the restricted right action on the semantic points. -/
theorem arithmeticActionArrow_iff
    (p q : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S)
    (g : MovingBasisGroup (D.baseChange (algebraMap R S))) :
    p.val.changeBasis g = q.val ↔ p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ g = q :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The equivalence recovers the native comparison with its original components. -/
theorem arithmeticActionEquivalence_map
    {p q : InducedCategory _ (arithmeticActionObject E₀ E₁ d₀ d₁ D L₀ L₁ S)} (f : p ⟶ q) :
    ((arithmeticActionEquivalence E₀ E₁ d₀ d₁ D L₀ L₁ S).functor.map f).hom =
      NaturalLinearComparison.ofActionWitness f.hom := rfl

end SHIGURE.PolynomialRealizations
