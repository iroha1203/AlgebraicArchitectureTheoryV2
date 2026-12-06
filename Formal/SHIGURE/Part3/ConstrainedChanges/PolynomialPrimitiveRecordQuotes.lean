import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialPrimitiveRecordRules

/-! # Genuine primitive-record quotes and original model recovery

Definition 8.5's primitive polynomials are generated slot by slot by actual
C/X/add/mul trees and then assembled by the original finite record rule.
The final rule domain gives the degree bounds and all original required
Laws. Evaluation and generic coefficient extraction recover every original
independent natural model in both directions.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges

open MvPolynomial PolynomialRealizations PolynomialExpressionRules

variable {sig : Signature.{u}} {rank : sig.SortType → ℕ}
  [Finite sig.Total] [Finite sig.Quantity]
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {R : Type u} [CommRing R] {L : Type u}
  (degree : PrimitiveDegreeBounds sig) (equations : L → ActualPolynomialEquation sig)

/-- Read the original coefficient structure at a defined assembly root.
The explicit result type keeps dependent RuleData projections out of later
native-model and coefficient-method inference. -/
def primitiveRecordValue
    (e : RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank))) :
    CoefficientStructure R sig rank := e.eval

/-- Embed the genuine scalar arithmetic grammar into one actual typed
primitive-output slot of the whole record grammar. -/
def primitiveSlotSubstitution (slot : PrimitiveOutputSlot sig rank) :
    RuleExpressionSubstitution (S := arithmeticShape)
      (S' := primitiveRecordShape (sig := sig) (rank := rank)) (arithmeticRules R (slot.variables sig rank))
      (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) where
  onType _ := some slot
  rule a p := OpenRuleExpr.app (R := primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
    (PrimitiveRecordRule.arithmetic slot a) p (fun j => OpenRuleExpr.var j)

/-- The slot embedding preserves each actual original arithmetic
interpretation and domain, not an assumed whole-record correspondence. -/
theorem primitiveSlotSubstitution_sound (slot : PrimitiveOutputSlot sig rank) :
    RuleExpressionSubstitutionSound (primitiveSlotSubstitution (sig := sig) (rank := rank) (R := R) degree equations slot)
      (fun _ p => p) := by
  intro a p values defined
  exact OpenRuleEvaluates.app
    (S := primitiveRecordShape (sig := sig) (rank := rank))
    (R := primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
    (Γ := fun _ : Fin (arithmeticShape.arity a) => some slot)
    (inputs := fun j => (show MvPolynomial (slot.variables sig rank) R from values j))
    (PrimitiveRecordRule.arithmetic slot a) p (fun j => OpenRuleExpr.var j)
    (fun j => (show MvPolynomial (slot.variables sig rank) R from values j))
    (fun j => OpenRuleEvaluates.var j) (Set.mem_univ _)

/-- Quote a full primitive polynomial by actual target-slot expressions,
through the genuine syntax substitution already proved sound. -/
def primitiveSlotQuote (slot : PrimitiveOutputSlot sig rank)
    (p : MvPolynomial (slot.variables sig rank) R) :
    RuleExpr (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (some slot) :=
  (primitiveSlotSubstitution (sig := sig) (rank := rank) (R := R) degree equations slot).expression (quote p)

/-- The target-slot quote evaluates to its entire original polynomial. -/
theorem primitiveSlotQuote_evaluates (slot : PrimitiveOutputSlot sig rank)
    (p : MvPolynomial (slot.variables sig rank) R) :
    RuleEvaluates (primitiveSlotQuote (sig := sig) (rank := rank) (R := R) degree equations slot p) p := by
  have evaluated := (primitiveSlotSubstitution (sig := sig) (rank := rank) (R := R) degree equations slot).expression_evaluates
    (fun _ q => q) (primitiveSlotSubstitution_sound (sig := sig) (rank := rank) (R := R) degree equations slot)
    (evaluate_evaluates (quote p))
  change RuleEvaluates (primitiveSlotQuote (sig := sig) (rank := rank) (R := R) degree equations slot p) (evaluate (quote p)) at evaluated
  rw [evaluate_quote] at evaluated
  exact evaluated

/-- The assembly rule takes genuine quoted expressions at every actual
primitive-output slot; its own parameter supplies no completed record. -/
def primitiveRecordQuote (C : CoefficientStructure R sig rank) :
    RuleExpr (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank)) :=
  RuleExpr.app (R := primitiveRecordRules (sig := sig) (rank := rank) R degree equations) PrimitiveRecordRule.assemble PUnit.unit
    (fun j : Fin (Nat.card (PrimitiveOutputSlot sig rank)) =>
      primitiveSlotQuote (sig := sig) (rank := rank) (R := R) degree equations ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm j)
        (coefficientStructureInputEquiv (sig := sig) (rank := rank) R C j))

/-- If the original full coefficient record satisfies the prescribed
degree and Law tests, its actual arithmetic/assembly quote evaluates to it. -/
theorem primitiveRecordQuote_evaluates (C : CoefficientStructure R sig rank)
    (bounded : C.HasDegreeBounds degree)
    (laws : ∀ l j m, coeff m ((equations l).residual C.toNatural j) = 0) :
    RuleEvaluates (primitiveRecordQuote (sig := sig) (rank := rank) (R := R) degree equations C) C := by
  have defined : (PUnit.unit, coefficientStructureInputEquiv (sig := sig) (rank := rank) R C) ∈
      (primitiveRecordRules (sig := sig) (rank := rank) R degree equations).domain PrimitiveRecordRule.assemble := by
    apply (primitiveRecordRules_assemble_domain (sig := sig) (rank := rank) R degree equations PUnit.unit _).2
    rw [Equiv.symm_apply_apply]
    exact ⟨bounded, laws⟩
  have evaluated := RuleEvaluates.app (R := primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
    PrimitiveRecordRule.assemble PUnit.unit
    (fun j : Fin (Nat.card (PrimitiveOutputSlot sig rank)) =>
      primitiveSlotQuote (sig := sig) (rank := rank) (R := R) degree equations ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm j)
        (coefficientStructureInputEquiv (sig := sig) (rank := rank) R C j))
    (coefficientStructureInputEquiv (sig := sig) (rank := rank) R C)
    (fun j => primitiveSlotQuote_evaluates (sig := sig) (rank := rank) (R := R) degree equations _ _) defined
  change RuleEvaluates (primitiveRecordQuote (sig := sig) (rank := rank) (R := R) degree equations C)
    ((coefficientStructureInputEquiv (sig := sig) (rank := rank) R).symm (coefficientStructureInputEquiv (sig := sig) (rank := rank) R C)) at evaluated
  simpa only [Equiv.symm_apply_apply] using evaluated

/-- The independent semantic test on final records reads original bounds
and original Law residuals; auxiliary polynomial slots are unrestricted. -/
def primitiveRecordAdmissible : AdmissibleData (primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
  | some _ => Set.univ
  | none => {C | C.HasDegreeBounds degree ∧
      ∀ l j m, coeff m ((equations l).residual C.toNatural j) = 0}

/-- Local soundness is generated by the original assembly domain. No
object-generation or completeness statement is supplied as a premise. -/
theorem primitiveRecord_locallySound :
    LocallySound (primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
      (primitiveRecordAdmissible (sig := sig) (rank := rank) (R := R) degree equations) := by
  intro r p values defined allowed
  cases r with
  | arithmetic slot a => exact Set.mem_univ _
  | assemble => exact defined

/-- Every actual defined final candidate satisfies the original degree
and Law tests, by induction over its genuine primitive-generation tree. -/
theorem primitiveRecordCandidate_admissible
    (e : RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank))) :
    (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e).HasDegreeBounds degree ∧
      ∀ l j m, coeff m ((equations l).residual
        (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e).toNatural j) = 0 :=
  e.admissible (primitiveRecordAdmissible (sig := sig) (rank := rank) (R := R) degree equations)
    (primitiveRecord_locallySound (sig := sig) (rank := rank) (R := R) degree equations)

/-- A lawful bounded coefficient record is an actual defined root
candidate whose evaluation proof is generated by its arithmetic quote. -/
def primitiveRecordCandidate (C : CoefficientStructure R sig rank)
    (bounded : C.HasDegreeBounds degree)
    (laws : ∀ l j m, coeff m ((equations l).residual C.toNatural j) = 0) :
    RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank)) :=
  ⟨primitiveRecordQuote (sig := sig) (rank := rank) (R := R) degree equations C, ⟨C,
    primitiveRecordQuote_evaluates (sig := sig) (rank := rank) (R := R) degree equations C bounded laws⟩⟩

/-- Whole root-candidate evaluation retains every original total and
quantity polynomial, not only its bounded coordinate projection. -/
theorem primitiveRecordCandidate_eval (C : CoefficientStructure R sig rank)
    (bounded : C.HasDegreeBounds degree)
    (laws : ∀ l j m, coeff m ((equations l).residual C.toNatural j) = 0) :
    (primitiveRecordCandidate (sig := sig) (rank := rank) (R := R) degree equations C bounded laws).eval = C :=
  (RuleCandidate.eval_eq_iff _ _).2
    (primitiveRecordQuote_evaluates (sig := sig) (rank := rank) (R := R) degree equations C bounded laws)

/-- Evaluate any actually generated final record as the original lawful
natural model on all coefficient algebras. -/
def primitiveRecordEvaluateModel
    (e : RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank))) :
    NaturalModel R (equationTheory equations) rank :=
  naturalModelOfResidualCoefficients equations (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e).toNatural
    (primitiveRecordCandidate_admissible (sig := sig) (rank := rank) (R := R) degree equations e).2

/-- The independent evaluated model has the prescribed original degree
bounds, proved by generic coefficient extraction of the assembled record. -/
theorem primitiveRecordEvaluateModel_bounded
    (e : RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank))) :
    (primitiveRecordEvaluateModel (sig := sig) (rank := rank) (R := R) degree equations e).val.HasDegreeBounds degree := by
  change (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e).toNatural.coefficients.HasDegreeBounds degree
  rw [CoefficientStructure.coefficients_toNatural]
  exact (primitiveRecordCandidate_admissible (sig := sig) (rank := rank) (R := R) degree equations e).1

/-- Quote an independently supplied all-algebra natural model through its
actual generic primitive coefficients and the genuine assembly grammar. -/
def primitiveRecordQuoteModel (A : NaturalModel R (equationTheory equations) rank)
    (bounded : A.val.HasDegreeBounds degree) :
    RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank)) :=
  primitiveRecordCandidate (sig := sig) (rank := rank) (R := R) degree equations A.val.coefficients bounded (by
    have laws := (equationTheory_holds_all_iff_coeff_zero equations A.val).1 A.property
    simpa only [NaturalStructure.toNatural_coefficients] using laws)

/-- Whole original natural-model recovery includes every primitive and
every required Law over all algebras; no image definition is used. -/
theorem primitiveRecordEvaluateModel_quoteModel
    (A : NaturalModel R (equationTheory equations) rank)
    (bounded : A.val.HasDegreeBounds degree) :
    primitiveRecordEvaluateModel (sig := sig) (rank := rank) (R := R) degree equations
      (primitiveRecordQuoteModel (sig := sig) (rank := rank) (R := R) degree equations A bounded) = A := by
  apply Subtype.ext
  change (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations
    (primitiveRecordQuoteModel (sig := sig) (rank := rank) (R := R) degree equations A bounded)).toNatural = A.val
  exact (congrArg CoefficientStructure.toNatural
    (primitiveRecordCandidate_eval (sig := sig) (rank := rank) (R := R) degree equations A.val.coefficients bounded _)).trans
      A.val.toNatural_coefficients

/-- Conversely, evaluating a generated candidate and quoting its original
model returns the same whole coefficient record normal form. -/
theorem primitiveRecordQuoteModel_evaluate_record
    (e : RuleCandidate (S := primitiveRecordShape (sig := sig) (rank := rank)) (primitiveRecordRules (sig := sig) (rank := rank) R degree equations) (none : Option (PrimitiveOutputSlot sig rank))) :
    (primitiveRecordQuoteModel (sig := sig) (rank := rank) (R := R) degree equations (primitiveRecordEvaluateModel (sig := sig) (rank := rank) (R := R) degree equations e)
      (primitiveRecordEvaluateModel_bounded (sig := sig) (rank := rank) (R := R) degree equations e)).eval =
        primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e :=
  (primitiveRecordCandidate_eval (sig := sig) (rank := rank) (R := R) degree equations
    (primitiveRecordEvaluateModel (sig := sig) (rank := rank) (R := R) degree equations e).val.coefficients
    (primitiveRecordEvaluateModel_bounded (sig := sig) (rank := rank) (R := R) degree equations e) _).trans
      (primitiveRecordValue (sig := sig) (rank := rank) (R := R) degree equations e).coefficients_toNatural

end SHIGURE.ConstrainedChanges
