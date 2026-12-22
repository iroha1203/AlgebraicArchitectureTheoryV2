import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRules
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Undefined, rejected and accepted primitive records (Equation 22.5)

The three existing rules of Chapter 8 have exactly the same arity. The
second candidate is generated and defined, yet fails its own predicate.
The third rule has empty domain even though the value test is unrestricted.

## Implementation notes

Use the existing Chapter 8 nullary Boolean rules to separate the three tests of
Equation (22.5). A rule defined everywhere could illustrate rejection of an output but
could never exhibit the independent failure of a domain test.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.RuleExamples

open ConstrainedChanges ConstrainedChanges.Examples

/-- A single named raw datum, with a compatible entry on every finite support. -/
private def bit (X : Type) : X ≃ Tables (fun _ : Unit => X) where
  toFun x := Tables.read fun _ => x
  invFun t := t.value ()
  left_inv _ := rfl
  right_inv _ := Tables.ext fun _ => rfl

/-- The rule's parameter is kept in a separate named table. -/
private def labels (b : Bool) : Labels (nullaryBooleanRule b) where
  Data _ := Tables (fun _ : Unit => Bool)
  Parameter _ := Tables (fun _ : Unit => PUnit.{1})
  data _ := bit Bool
  parameter _ := bit PUnit.{1}

/-- A generated, defined local expression. -/
theorem evaluates (b : Bool) :
    RuleEvaluates (((labels b).read (booleanAllowed b)).expression (nullaryBooleanExpression b))
      (bit Bool b) :=
  ((labels b).evaluates_iff (booleanAllowed b) _ _).mp (nullary_boolean_evaluates b)

/-- Positive admissibility at the generated value. -/
theorem accepts : bit Bool true ∈ ((labels true).view (booleanAllowed true)).predicates PUnit.unit :=
  ((labels true).admissible_iff (booleanAllowed true) _ true).mp rfl

/-- Generation and definedness do not imply admissibility in the local record. -/
theorem rejects : bit Bool false ∉ ((labels false).view (booleanAllowed false)).predicates PUnit.unit :=
  fun h => Bool.false_ne_true (((labels false).admissible_iff (booleanAllowed false) _ false).mpr h)

/-- An independently admitted record in the same presentation. -/
theorem still_accepts :
    bit Bool true ∈ ((labels false).view (booleanAllowed false)).predicates PUnit.unit :=
  ((labels false).admissible_iff (booleanAllowed false) _ true).mp rfl

/-- That admitted value cannot be obtained by reinterpreting the false expression. -/
theorem wrong_output :
    ¬ RuleEvaluates (((labels false).read (booleanAllowed false)).expression
      (nullaryBooleanExpression false)) (bit Bool true) := by
  intro h
  exact Bool.false_ne_true ((bit Bool).injective (ruleEvaluates_unique (evaluates false) h))

/-- Use the original Boolean labels for the Chapter 8 rule with empty domain. -/
private def empty : Labels undefinedNullaryBooleanRule where
  Data _ := Tables (fun _ : Unit => Bool)
  Parameter _ := Tables (fun _ : Unit => PUnit.{1})
  data _ := bit Bool
  parameter _ := bit PUnit.{1}

/-- Allow both possible outputs so that any failure is due solely to undefinedness. -/
private def all : AdmissibleData undefinedNullaryBooleanRule := fun _ => Set.univ

/-- No possible table is an output of the empty-domain application. -/
theorem undefined (x : Tables (fun _ : Unit => Bool)) :
    ¬ RuleEvaluates ((empty.read all).expression
      (RuleExpr.app PUnit.unit PUnit.unit (fun i => Fin.elim0 i))) x := by
  obtain ⟨b,rfl⟩ := (bit Bool).surjective x
  intro h
  exact undefined_nullary_not_evaluates b ((empty.evaluates_iff all _ b).mpr h)

end SHIGURE.Reconstruction.Relative.RuleExamples
