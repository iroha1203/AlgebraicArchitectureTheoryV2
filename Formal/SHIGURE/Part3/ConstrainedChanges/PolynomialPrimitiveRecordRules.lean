import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionRules
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationResiduals
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finite.Sum

/-! # Actual typed primitive-polynomial record assembly

Definition 8.5 assembles the polynomials of every original total operation
and quantity into the existing CoefficientStructure. Each output coordinate
has its own original ordered input-coordinate type. Arithmetic rules remain
unbounded; the final assembly rule checks the prescribed degree bounds and
all actual Law residual coefficients.

## Implementation notes

The output is the existing CoefficientStructure, not a new semantic record
type. Its finite input enumeration uses mathlib's dependent Pi equivalence,
so empty output families and repeated input positions remain present. The
assembly parameter is only PUnit: neither a whole record nor a finished
equivalence is supplied as a primitive parameter.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges

open MvPolynomial PolynomialRealizations PolynomialExpressionRules

variable (sig : Signature.{u}) (rank : sig.SortType → ℕ)

/-- Every original primitive output coordinate is one independent
polynomial slot. Quantities and total operations retain distinct tags. -/
abbrev PrimitiveOutputSlot :=
  (Σ f : sig.Total, Fin (rank (sig.totalArity f).output)) ⊕
    (Σ q : sig.Quantity, Fin (rank (sig.quantityArity q).output))

/-- Read the slot's original ordered input list, including repetitions. -/
def PrimitiveOutputSlot.inputs : PrimitiveOutputSlot sig rank → List sig.SortType
  | .inl ⟨f, _⟩ => (sig.totalArity f).inputs
  | .inr ⟨q, _⟩ => (sig.quantityArity q).inputs

/-- The actual typed variable coordinates at one primitive output slot. -/
abbrev PrimitiveOutputSlot.variables (s : PrimitiveOutputSlot sig rank) :=
  InputCoordinate rank (s.inputs sig rank)

variable {sig rank}

/-- Existing primitive coefficient structures are exactly the dependent
families of their original per-output polynomials. -/
def coefficientStructureSlotEquiv (R : Type u) [CommRing R] :
    CoefficientStructure R sig rank ≃
      ((s : PrimitiveOutputSlot sig rank) → MvPolynomial (s.variables sig rank) R) where
  toFun C
    | .inl ⟨f, j⟩ => C.total f j
    | .inr ⟨q, j⟩ => C.quantity q j
  invFun values := {
    total := fun f j => values (.inl ⟨f, j⟩)
    quantity := fun q j => values (.inr ⟨q, j⟩) }
  left_inv C := by cases C; rfl
  right_inv values := by
    funext s
    cases s <;> rfl

variable [Finite sig.Total] [Finite sig.Quantity]

/-- The actual Sum of the two finite Sigma families of output coordinates
is finite; no finiteness of all theory morphisms is involved. -/
instance primitiveOutputSlotFinite : Finite (PrimitiveOutputSlot sig rank) := by
  unfold PrimitiveOutputSlot
  infer_instance

/-- A canonical finite enumeration uses all actual primitive output slots,
including the empty family when every output rank is zero. -/
def primitiveOutputSlotEnumeration :
    PrimitiveOutputSlot sig rank ≃ Fin (Nat.card (PrimitiveOutputSlot sig rank)) :=
  Finite.equivFin _

/-- The complete finite input tuple for assembly is the existing whole
coefficient structure, reindexed through mathlib's dependent Pi equivalence. -/
def coefficientStructureInputEquiv (R : Type u) [CommRing R] :
    CoefficientStructure R sig rank ≃
      ((j : Fin (Nat.card (PrimitiveOutputSlot sig rank))) →
        MvPolynomial ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm j
          |>.variables sig rank) R) :=
  (coefficientStructureSlotEquiv R).trans
    (Equiv.piCongrLeft' (fun s : PrimitiveOutputSlot sig rank =>
      MvPolynomial (s.variables sig rank) R) primitiveOutputSlotEnumeration)

/-- Arithmetic at an actual output slot and the final finite assembly rule
are the only primitive generators of this record grammar. -/
inductive PrimitiveRecordRule
  | arithmetic (slot : PrimitiveOutputSlot sig rank) (operation : ArithmeticRule)
  | assemble

/-- Polynomial slots and the original coefficient record are distinct
types. The final rule takes one input at every original output slot. -/
def primitiveRecordShape : RuleShape.{u} where
  TypeName := Option (PrimitiveOutputSlot sig rank)
  outputType := none
  Rule := PrimitiveRecordRule (sig := sig) (rank := rank)
  arity
    | PrimitiveRecordRule.arithmetic _ a => arithmeticShape.arity a
    | PrimitiveRecordRule.assemble => Nat.card (PrimitiveOutputSlot sig rank)
  inputType
    | PrimitiveRecordRule.arithmetic slot _, _ => some slot
    | PrimitiveRecordRule.assemble, j => some (primitiveOutputSlotEnumeration.symm j)
  resultType
    | PrimitiveRecordRule.arithmetic slot _ => some slot
    | PrimitiveRecordRule.assemble => none

/-- The record grammar's data are actual full polynomials and the existing
CoefficientStructure, with no additional certificate fields. -/
def primitiveRecordData (R : Type u) [CommRing R] :
    Option (PrimitiveOutputSlot sig rank) → Type u
  | some slot => MvPolynomial (slot.variables sig rank) R
  | none => CoefficientStructure R sig rank

/-- Arithmetic parameters retain only scalars and typed variable names;
assembly has no completed record as its parameter. -/
def primitiveRecordParameter (R : Type u) [CommRing R] :
    PrimitiveRecordRule (sig := sig) (rank := rank) → Type u
  | PrimitiveRecordRule.arithmetic slot a => (arithmeticRules R (slot.variables sig rank)).Parameter a
  | PrimitiveRecordRule.assemble => PUnit

variable (R : Type u) [CommRing R] {L : Type u}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  (degree : PrimitiveDegreeBounds sig) (equations : L → ActualPolynomialEquation sig)

/-- The actual Hpoly primitive-record rules. Every final Law residual is
tested at every original output and monomial; intermediate arithmetic is
retained in full and the final degree condition is checked at assembly. -/
def primitiveRecordRules : RuleData (primitiveRecordShape (sig := sig) (rank := rank)) where
  Data := primitiveRecordData R
  Parameter := primitiveRecordParameter R
  domain
    | PrimitiveRecordRule.arithmetic _ _ => Set.univ
    | PrimitiveRecordRule.assemble => {x | let C := (coefficientStructureInputEquiv R).symm x.2
        C.HasDegreeBounds degree ∧
          ∀ l j m, coeff m ((equations l).residual C.toNatural j) = 0}
  interpret
    | PrimitiveRecordRule.arithmetic slot a, x =>
        (arithmeticRules R (slot.variables sig rank)).interpret a
          ⟨(x.val.1, fun j => x.val.2 j), Set.mem_univ _⟩
    | PrimitiveRecordRule.assemble, x => (coefficientStructureInputEquiv R).symm x.val.2

/-- The final rule's original domain is precisely the degree test and the
whole original Law residual test on its assembled coefficient structure. -/
theorem primitiveRecordRules_assemble_domain
    (p : (primitiveRecordRules R degree equations).Parameter PrimitiveRecordRule.assemble)
    (values : (j : Fin (Nat.card (PrimitiveOutputSlot sig rank))) →
      MvPolynomial (primitiveOutputSlotEnumeration.symm j |>.variables sig rank) R) :
    (p, values) ∈ (primitiveRecordRules R degree equations).domain PrimitiveRecordRule.assemble ↔
      ((coefficientStructureInputEquiv R).symm values).HasDegreeBounds degree ∧
        ∀ l j m, coeff m ((equations l).residual
          ((coefficientStructureInputEquiv R).symm values).toNatural j) = 0 := Iff.rfl

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- All original primitive polynomial data survive the finite enumeration
and final assembly, including in rank zero and empty primitive vocabularies. -/
theorem primitiveRecord_assemble_inputs (C : CoefficientStructure R sig rank) :
    (coefficientStructureInputEquiv R).symm (coefficientStructureInputEquiv R C) = C :=
  (coefficientStructureInputEquiv R).symm_apply_apply C

end SHIGURE.ConstrainedChanges
