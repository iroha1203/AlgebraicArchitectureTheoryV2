import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # Actual open expressions in primitive admissible rules

Definition 8.5's substitutions can replace one typed generator by a genuine
expression whose arity differs from the original rule. Open expressions add
typed placeholders to the existing RuleExpr constructors. Instantiation
returns the original closed RuleExpr, and evaluation uses the original
RuleData domains and interpretations at every application.

## Implementation notes

Placeholder indices retain their original types, including repeated types
and empty input families. No common-shape or equal-arity premise is imposed
on later expression substitutions. Intermediate expressions carry no degree
truncation; boundedness is tested on their final polynomial values.
-/

universe u v w z

namespace SHIGURE.ConstrainedChanges

variable {S : RuleShape.{u}} (R : RuleData.{u,v} S)
  {ι : Type w} (Γ : ι → S.TypeName)

/-- An open expression uses the original primitive applications and typed
input placeholders. Its applications have exactly the original rule arity. -/
inductive OpenRuleExpr : S.TypeName → Type (max u v w)
  | var (j : ι) : OpenRuleExpr (Γ j)
  | app (r : S.Rule) (p : R.Parameter r)
      (arguments : (j : Fin (S.arity r)) → OpenRuleExpr (S.inputType r j)) :
      OpenRuleExpr (S.resultType r)

variable {R Γ}

/-- Fill all placeholders with actual closed RuleExpr trees, retaining the
original primitive symbols and their partial application domains. -/
def OpenRuleExpr.instantiate (arguments : (j : ι) → RuleExpr R (Γ j)) :
    {i : S.TypeName} → OpenRuleExpr R Γ i → RuleExpr R i
  | _, .var j => arguments j
  | _, .app r p children =>
      .app r p (fun j => (children j).instantiate arguments)

/-- Substitute genuine open trees for the original typed placeholders. -/
def OpenRuleExpr.substitute {κ : Type z} {Δ : κ → S.TypeName}
    (arguments : (j : ι) → OpenRuleExpr R Δ (Γ j)) :
    {i : S.TypeName} → OpenRuleExpr R Γ i → OpenRuleExpr R Δ i
  | _, .var j => arguments j
  | _, .app r p children =>
      .app r p (fun j => (children j).substitute arguments)

/-- Instantiating a placeholder returns the original supplied closed tree. -/
theorem OpenRuleExpr.instantiate_var (arguments : (j : ι) → RuleExpr R (Γ j)) (j : ι) :
    (OpenRuleExpr.var j).instantiate arguments = arguments j := rfl

/-- Substitution by the original variables preserves the whole open tree. -/
theorem OpenRuleExpr.substitute_var {i : S.TypeName} (e : OpenRuleExpr R Γ i) :
    e.substitute (fun j => OpenRuleExpr.var j) = e := by
  induction e with
  | var j => rfl
  | app r p children ih =>
      exact congrArg (OpenRuleExpr.app r p) (funext ih)

/-- Substitution composes by genuine tree substitution, including nullary
applications and repeated placeholders. -/
theorem OpenRuleExpr.substitute_substitute {κ : Type z} {Δ : κ → S.TypeName}
    {ν : Type*} {Ε : ν → S.TypeName}
    (first : (j : ι) → OpenRuleExpr R Δ (Γ j))
    (second : (j : κ) → OpenRuleExpr R Ε (Δ j))
    {i : S.TypeName} (e : OpenRuleExpr R Γ i) :
    (e.substitute first).substitute second =
      e.substitute (fun j => (first j).substitute second) := by
  induction e with
  | var j => rfl
  | app r p children ih =>
      exact congrArg (OpenRuleExpr.app r p) (funext ih)

/-- Closed instantiation after open substitution is the same original
closed RuleExpr as direct instantiation of the substituted inputs. -/
theorem OpenRuleExpr.instantiate_substitute {κ : Type z} {Δ : κ → S.TypeName}
    (first : (j : ι) → OpenRuleExpr R Δ (Γ j))
    (second : (j : κ) → RuleExpr R (Δ j))
    {i : S.TypeName} (e : OpenRuleExpr R Γ i) :
    (e.substitute first).instantiate second =
      e.instantiate (fun j => (first j).instantiate second) := by
  induction e with
  | var j => rfl
  | app r p children ih =>
      exact congrArg (RuleExpr.app r p) (funext ih)

/-- An open expression evaluates exactly through the original RuleData
domains. The only new evaluation case reads a supplied placeholder value. -/
inductive OpenRuleEvaluates (inputs : (j : ι) → R.Data (Γ j)) :
    {i : S.TypeName} → OpenRuleExpr R Γ i → R.Data i → Prop
  | var (j : ι) : OpenRuleEvaluates inputs (.var j) (inputs j)
  | app (r : S.Rule) (p : R.Parameter r)
      (arguments : (j : Fin (S.arity r)) → OpenRuleExpr R Γ (S.inputType r j))
      (values : (j : Fin (S.arity r)) → R.Data (S.inputType r j))
      (evaluated : ∀ j, OpenRuleEvaluates inputs (arguments j) (values j))
      (defined : (p, values) ∈ R.domain r) :
      OpenRuleEvaluates inputs (.app r p arguments) (R.interpret r ⟨(p, values), defined⟩)

/-- Filling an evaluated open expression with evaluated original closed
inputs yields an evaluation in the existing RuleEvaluates relation. -/
theorem OpenRuleEvaluates.instantiate
    {inputs : (j : ι) → R.Data (Γ j)} {i : S.TypeName}
    {e : OpenRuleExpr R Γ i} {value : R.Data i}
    (evaluated : OpenRuleEvaluates inputs e value)
    (arguments : (j : ι) → RuleExpr R (Γ j))
    (argumentValues : ∀ j, RuleEvaluates (arguments j) (inputs j)) :
    RuleEvaluates (e.instantiate arguments) value := by
  induction evaluated with
  | var j => exact argumentValues j
  | app r p children values evaluated defined ih =>
      exact RuleEvaluates.app r p (fun j => (children j).instantiate arguments) values ih defined

/-- Open evaluation is preserved by actual evaluated tree substitution,
without assuming totality of any primitive rule. -/
theorem OpenRuleEvaluates.substitute {κ : Type z} {Δ : κ → S.TypeName}
    {inputs : (j : ι) → R.Data (Γ j)} {i : S.TypeName}
    {e : OpenRuleExpr R Γ i} {value : R.Data i}
    (evaluated : OpenRuleEvaluates inputs e value)
    (arguments : (j : ι) → OpenRuleExpr R Δ (Γ j))
    (targetInputs : (j : κ) → R.Data (Δ j))
    (argumentValues : ∀ j, OpenRuleEvaluates targetInputs (arguments j) (inputs j)) :
    OpenRuleEvaluates targetInputs (e.substitute arguments) value := by
  induction evaluated with
  | var j => exact argumentValues j
  | app r p children values evaluated defined ih =>
      exact OpenRuleEvaluates.app r p (fun j => (children j).substitute arguments)
        values ih defined

end SHIGURE.ConstrainedChanges
