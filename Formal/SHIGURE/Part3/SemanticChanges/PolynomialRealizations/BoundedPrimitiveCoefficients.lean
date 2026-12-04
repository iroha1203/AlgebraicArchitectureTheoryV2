import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedMonomialCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalStructures
import Mathlib.Data.Finite.Sigma

/-! # Bounded primitive coefficient arrays and independent natural structures

Proposition 7.9 assigns one degree bound to each actual primitive. Typed input
positions, all output coordinates and constant monomials remain separate.
The semantic side consists of independent all-algebra natural maps satisfying
the bound on their generically extracted polynomials.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- The separate degree bound of each total primitive and quantity. -/
structure PrimitiveDegreeBounds (sig : Signature.{u}) where
  total : sig.Total → ℕ
  quantity : sig.Quantity → ℕ

variable {sig : Signature.{u}} {rank : sig.SortType → ℕ}

/-- Input coordinates are finite even when the whole sort vocabulary is infinite. -/
instance inputCoordinate_finite (rank : sig.SortType → ℕ) (Γ : List sig.SortType) :
    Finite (InputCoordinate rank Γ) := by
  have position_lt : ∀ {s : sig.SortType} (i : Var Γ s), i.position < Γ.length := by
    intro s i
    induction i with
    | here => exact Nat.succ_pos _
    | there _ ih => exact Nat.succ_lt_succ ih
  letI : Finite (Σ s, Var Γ s) :=
    Finite.of_injective (fun i => (⟨i.2.position, position_lt i.2⟩ : Fin Γ.length))
      (fun _ _ h => Var.position_injective Γ (congrArg Fin.val h))
  exact inferInstance

/-- Every total primitive retains its own output coordinate and bounded input monomial. -/
abbrev BoundedTotalCoefficientIndex (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :=
  Σ f : sig.Total, Fin (rank (sig.totalArity f).output) ×
    BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f)

/-- Quantity coefficients retain the quantity's own arity and degree bound. -/
abbrev BoundedQuantityCoefficientIndex (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :=
  Σ q : sig.Quantity, Fin (rank (sig.quantityArity q).output) ×
    BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q)

/-- The complete coefficient coordinates of a bounded primitive structure. -/
abbrev BoundedPrimitiveCoefficientIndex (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) :=
  BoundedTotalCoefficientIndex rank d ⊕ BoundedQuantityCoefficientIndex rank d

variable {R : Type u} [CommRing R] (d : PrimitiveDegreeBounds sig)

/-- Degree bounds on the actual primitive polynomials; this property does not encode a chosen array. -/
def CoefficientStructure.HasDegreeBounds (C : CoefficientStructure R sig rank) : Prop :=
  (∀ f j, C.total f j ∈ MvPolynomial.restrictTotalDegree _ R (d.total f)) ∧
  (∀ q j, C.quantity q j ∈ MvPolynomial.restrictTotalDegree _ R (d.quantity q))

/-- Semantic degree is measured by generic extraction, on all coefficient algebras. -/
def NaturalStructure.HasDegreeBounds (A : NaturalStructure R sig rank) : Prop :=
  A.coefficients.HasDegreeBounds d

/-- Assemble the actual primitive polynomials from their separately bounded coefficient entries. -/
def boundedCoefficientStructure (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    CoefficientStructure R sig rank where
  total f j := (boundedPolynomialEquiv R _ (d.total f) (fun ν => c (.inl ⟨f, j, ν⟩))).val
  quantity q j := (boundedPolynomialEquiv R _ (d.quantity q) (fun ν => c (.inr ⟨q, j, ν⟩))).val

/-- The assembled coefficient structure satisfies precisely the prescribed bounds. -/
theorem boundedCoefficientStructure_hasDegreeBounds
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    (boundedCoefficientStructure d c).HasDegreeBounds d :=
  ⟨fun f j => (boundedPolynomialEquiv R _ (d.total f) (fun ν => c (.inl ⟨f, j, ν⟩))).property,
    fun q j => (boundedPolynomialEquiv R _ (d.quantity q) (fun ν => c (.inr ⟨q, j, ν⟩))).property⟩

/-- All bounded coefficient structures, with both inverses retaining every original entry. -/
def boundedCoefficientStructureEquiv :
    (BoundedPrimitiveCoefficientIndex rank d → R) ≃
      {C : CoefficientStructure R sig rank // C.HasDegreeBounds d} where
  toFun c := ⟨boundedCoefficientStructure d c, boundedCoefficientStructure_hasDegreeBounds d c⟩
  invFun C
    | .inl ⟨f, j, ν⟩ => coeff ν.val (C.val.total f j)
    | .inr ⟨q, j, ν⟩ => coeff ν.val (C.val.quantity q j)
  left_inv c := by
    funext v
    cases v with
    | inl v => exact boundedPolynomialEquiv_coeff R _ (d.total v.1) _ v.2.2
    | inr v => exact boundedPolynomialEquiv_coeff R _ (d.quantity v.1) _ v.2.2
  right_inv C := by
    apply Subtype.ext
    apply CoefficientStructure.ext
    · funext f j
      have h := (boundedPolynomialEquiv R _ (d.total f)).apply_symm_apply
        ⟨C.val.total f j, C.property.1 f j⟩
      simpa only [boundedPolynomialEquiv_symm_apply] using congrArg Subtype.val h
    · funext q j
      have h := (boundedPolynomialEquiv R _ (d.quantity q)).apply_symm_apply
        ⟨C.val.quantity q j, C.property.2 q j⟩
      simpa only [boundedPolynomialEquiv_symm_apply] using congrArg Subtype.val h

/-- Restrict the independent primitive polynomial correspondence by the same degree condition. -/
def boundedStructurePolynomialEquiv :
    {C : CoefficientStructure R sig rank // C.HasDegreeBounds d} ≃
      {A : NaturalStructure R sig rank // A.HasDegreeBounds d} :=
  (structurePolynomialEquiv (R := R) (sig := sig) (rank := rank)).subtypeEquiv (by
    intro C
    change C.HasDegreeBounds d ↔ C.toNatural.coefficients.HasDegreeBounds d
    rw [CoefficientStructure.coefficients_toNatural])

/-- Proposition 7.9's finite coefficient arrays recover every independently supplied
bounded natural primitive family, with no finite-primitive hypothesis. -/
def boundedPrimitivePolynomialEquiv :
    (BoundedPrimitiveCoefficientIndex rank d → R) ≃
      {A : NaturalStructure R sig rank // A.HasDegreeBounds d} :=
  (boundedCoefficientStructureEquiv d).trans (boundedStructurePolynomialEquiv d)

/-- Reading an original total coefficient at the inverse recovers the exact bounded entry. -/
theorem boundedPrimitivePolynomialEquiv_symm_total
    (A : {A : NaturalStructure R sig rank // A.HasDegreeBounds d})
    (f : sig.Total) (j : Fin (rank (sig.totalArity f).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f)) :
    (boundedPrimitivePolynomialEquiv d).symm A (.inl ⟨f, j, ν⟩) =
      coeff ν.val (A.val.coefficients.total f j) := rfl

/-- Quantity coefficient readout keeps the original quantity and its arity. -/
theorem boundedPrimitivePolynomialEquiv_symm_quantity
    (A : {A : NaturalStructure R sig rank // A.HasDegreeBounds d})
    (q : sig.Quantity) (j : Fin (rank (sig.quantityArity q).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q)) :
    (boundedPrimitivePolynomialEquiv d).symm A (.inr ⟨q, j, ν⟩) =
      coeff ν.val (A.val.coefficients.quantity q j) := rfl

end SHIGURE.PolynomialRealizations
