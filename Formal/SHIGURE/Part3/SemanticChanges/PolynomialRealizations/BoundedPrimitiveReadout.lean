import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureCoefficientReadout
import Mathlib.Data.Finite.Sum

/-! # Finite bounded primitive coefficients and actual structure readout

These APIs for Proposition 7.9 retain each primitive's typed input positions,
output coordinates and constant monomial. Finiteness of the coefficient index
uses only finitely many total and quantity symbols: each individual arity has
finite scalar coordinates even for an infinite sort vocabulary. Coefficient
readout and all-algebra semantic uniqueness do not require finite symbol types.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {sig : Signature.{u}} {rank : sig.SortType → ℕ}

/-- The total coefficient index is finite for finite total symbols; the sort
vocabulary remains arbitrary, using `inputCoordinate_finite` at each arity. -/
instance boundedTotalCoefficientIndex_finite [Finite sig.Total]
    (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :
    Finite (BoundedTotalCoefficientIndex rank d) := by
  change Finite (Σ f : sig.Total, Fin (rank (sig.totalArity f).output) ×
    BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f))
  infer_instance

/-- The quantity coefficient index is finite for finite quantity symbols,
independently of the number of sorts or the coefficient ring. -/
instance boundedQuantityCoefficientIndex_finite [Finite sig.Quantity]
    (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :
    Finite (BoundedQuantityCoefficientIndex rank d) := by
  change Finite (Σ q : sig.Quantity, Fin (rank (sig.quantityArity q).output) ×
    BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q))
  infer_instance

/-- Proposition 7.9's complete primitive coefficient index is finite when its
two symbol types are finite; no finite-sort premise is needed. -/
instance boundedPrimitiveCoefficientIndex_finite [Finite sig.Total] [Finite sig.Quantity]
    (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :
    Finite (BoundedPrimitiveCoefficientIndex rank d) := by
  change Finite (BoundedTotalCoefficientIndex rank d ⊕ BoundedQuantityCoefficientIndex rank d)
  infer_instance

variable {R : Type u} [CommRing R] (d : PrimitiveDegreeBounds sig)

/-- The bounded semantic chart extracts the assembled primitive polynomials;
this is the coefficient API connecting the two stages of the equivalence. -/
theorem boundedPrimitivePolynomialEquiv_coefficients
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    (boundedPrimitivePolynomialEquiv d c).val.coefficients = boundedCoefficientStructure d c := by
  change (boundedCoefficientStructure d c).toNatural.coefficients = _
  exact CoefficientStructure.coefficients_toNatural _

/-- Forward readout preserves every bounded total-operation coefficient,
including the constant monomial, at its original typed input arity. -/
theorem boundedPrimitivePolynomialEquiv_total_coeff
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (f : sig.Total) (j : Fin (rank (sig.totalArity f).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f)) :
    coeff ν.val ((boundedPrimitivePolynomialEquiv d c).val.coefficients.total f j) =
      c (.inl ⟨f, j, ν⟩) := by
  rw [boundedPrimitivePolynomialEquiv_coefficients]
  exact boundedPolynomialEquiv_coeff R _ (d.total f) _ ν

/-- Forward readout preserves every bounded quantity coefficient in its own
input and output coordinates, including degree zero. -/
theorem boundedPrimitivePolynomialEquiv_quantity_coeff
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (q : sig.Quantity) (j : Fin (rank (sig.quantityArity q).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q)) :
    coeff ν.val ((boundedPrimitivePolynomialEquiv d c).val.coefficients.quantity q j) =
      c (.inr ⟨q, j, ν⟩) := by
  rw [boundedPrimitivePolynomialEquiv_coefficients]
  exact boundedPolynomialEquiv_coeff R _ (d.quantity q) _ ν

/-- The chart's total-operation coefficients vanish above that operation's
own degree bound, as a consequence of polynomial construction. -/
theorem boundedPrimitivePolynomialEquiv_total_coeff_outside
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (f : sig.Total) (j : Fin (rank (sig.totalArity f).output))
    (ν : InputCoordinate rank (sig.totalArity f).inputs →₀ ℕ)
    (outside : ¬ ν.sum (fun _ e => e) ≤ d.total f) :
    coeff ν ((boundedPrimitivePolynomialEquiv d c).val.coefficients.total f j) = 0 := by
  rw [boundedPrimitivePolynomialEquiv_coefficients]
  exact boundedPolynomialEquiv_coeff_outside R _ (d.total f) _ ν outside

/-- The chart's quantity coefficients vanish above the quantity's independent
degree bound, without any additional vanishing premise. -/
theorem boundedPrimitivePolynomialEquiv_quantity_coeff_outside
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (q : sig.Quantity) (j : Fin (rank (sig.quantityArity q).output))
    (ν : InputCoordinate rank (sig.quantityArity q).inputs →₀ ℕ)
    (outside : ¬ ν.sum (fun _ e => e) ≤ d.quantity q) :
    coeff ν ((boundedPrimitivePolynomialEquiv d c).val.coefficients.quantity q j) = 0 := by
  rw [boundedPrimitivePolynomialEquiv_coefficients]
  exact boundedPolynomialEquiv_coeff_outside R _ (d.quantity q) _ ν outside

/-- The bounded coefficient entries of the semantic primitives jointly
distinguish coefficient arrays, with no finite-symbol assumption. -/
theorem boundedPrimitivePolynomialEquiv_eq_iff_coeff_eq
    (c c' : BoundedPrimitiveCoefficientIndex rank d → R) :
    c = c' ↔
      (∀ f j (ν : BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f)),
        coeff ν.val ((boundedPrimitivePolynomialEquiv d c).val.coefficients.total f j) =
          coeff ν.val ((boundedPrimitivePolynomialEquiv d c').val.coefficients.total f j)) ∧
      (∀ q j (ν : BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q)),
        coeff ν.val ((boundedPrimitivePolynomialEquiv d c).val.coefficients.quantity q j) =
          coeff ν.val ((boundedPrimitivePolynomialEquiv d c').val.coefficients.quantity q j)) := by
  constructor
  · intro h
    subst c'
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rintro ⟨ht, hq⟩
    funext v
    cases v with
    | inl v =>
      simpa only [boundedPrimitivePolynomialEquiv_total_coeff] using ht v.1 v.2.1 v.2.2
    | inr v =>
      simpa only [boundedPrimitivePolynomialEquiv_quantity_coeff] using hq v.1 v.2.1 v.2.2

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- On every coefficient algebra, each actual typed total-operation coordinate
evaluates its assembled bounded polynomial at the original assignment. -/
theorem boundedPrimitivePolynomialEquiv_toStructure_total_aeval
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (S : Type u) [CommRing S] [Algebra R S] (f : sig.Total)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.totalArity f).inputs)
    (j : Fin (rank (sig.totalArity f).output)) :
    ((boundedPrimitivePolynomialEquiv d c).val.toStructure S).total f xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs)
        ((boundedCoefficientStructure d c).total f j) := by
  rw [NaturalStructure.toStructure_total_aeval, boundedPrimitivePolynomialEquiv_coefficients]

/-- On every coefficient algebra, actual quantities evaluate their own
bounded polynomials, retaining the quantity's full typed arity. -/
theorem boundedPrimitivePolynomialEquiv_toStructure_quantity_aeval
    (c : BoundedPrimitiveCoefficientIndex rank d → R)
    (S : Type u) [CommRing S] [Algebra R S] (q : sig.Quantity)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.quantityArity q).inputs)
    (j : Fin (rank (sig.quantityArity q).output)) :
    ((boundedPrimitivePolynomialEquiv d c).val.toStructure S).quantity q xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs)
        ((boundedCoefficientStructure d c).quantity q j) := by
  rw [NaturalStructure.toStructure_quantity_aeval, boundedPrimitivePolynomialEquiv_coefficients]

/-- All-algebra equality in the actual Part I structure type determines every
bounded coefficient entry, using generic extraction's semantic faithfulness. -/
theorem boundedPrimitivePolynomialEquiv_eq_iff_toStructure_eq
    (c c' : BoundedPrimitiveCoefficientIndex rank d → R) :
    c = c' ↔ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (boundedPrimitivePolynomialEquiv d c).val.toStructure S =
        (boundedPrimitivePolynomialEquiv d c').val.toStructure S := by
  constructor
  · intro h S inst alg
    subst c'
    rfl
  · intro same
    apply (boundedPrimitivePolynomialEquiv (R := R) d).injective
    exact Subtype.ext (NaturalStructure.eq_of_toStructure_eq _ _ same)

end SHIGURE.PolynomialRealizations
