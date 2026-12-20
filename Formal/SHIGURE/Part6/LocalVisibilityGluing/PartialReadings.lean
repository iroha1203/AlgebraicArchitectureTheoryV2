import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Visibility

/-! # Definedness and outputs of Chapter 8 expressions

Setting 20.18 with the candidates of Definition 8.1.

## Implementation notes

An optional evaluation records the definedness bit without introducing
a distinguished element of the original codomain. The
output of a rule may still be a record. A second map sends such a
record to the resulting object, so multiple records may reach one object.
This auxiliary image ignores admissibility and the source. The file
`RuleOrbit` restricts to admissible records at a specified source.
-/

namespace SHIGURE.LocalVisibility

open ConstrainedChanges

universe u v x o z
variable {X : Type x} {O : Type o} {Z : Type z}

/-- Setting 20.18. A partial evaluation is visible precisely when the
reading determines both definedness and all values where defined. -/
theorem visible_partial_iff (r : X → O) (e : X → Option Z) :
    Visible r e ↔
      (∀ x y, r x = r y → (e x = none ↔ e y = none)) ∧
      (∀ x y, r x = r y → ∀ a b, e x = some a → e y = some b → a = b) := by
  rw [visible_iff]
  constructor
  · intro h
    refine ⟨fun x y he => by rw [h he], ?_⟩
    intro x y he a b hx hy
    exact Option.some.inj (hx.symm.trans ((h he).trans hy))
  · rintro ⟨hd, hv⟩ x y he
    cases hx : e x with
    | none => exact ((hd x y he).mp hx).symm
    | some a =>
      cases hy : e y with
      | none => exact hx.symm.trans ((hd x y he).mpr hy)
      | some b => exact congrArg some (hv x y he a b hx hy)

variable {S : RuleShape.{u}} (R : RuleData.{u,v} S)
variable (outcome : R.Data S.outputType → X)

/-- Setting 20.18. Output records of the closed evaluable applications
of Definition 8.1 are sent to their resulting objects. -/
def ruleTargets : Set X :=
  targets (Set.range (RuleCandidate.eval : RuleCandidate R S.outputType → _)) outcome

/-- Membership is witnessed by actual evaluation of the closed rule
expression. The choice of expression and output record is forgotten. -/
theorem mem_ruleTargets (x : X) :
    x ∈ ruleTargets R outcome ↔
      ∃ (a : RuleExpr R S.outputType) (y : R.Data S.outputType),
        RuleEvaluates a y ∧ outcome y = x := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.val, a.eval, a.evaluates, rfl⟩
  · rintro ⟨a, y, h, rfl⟩
    let c : RuleCandidate R S.outputType := ⟨a, y, h⟩
    exact ⟨y, ⟨c, (c.eval_eq_iff y).mpr h⟩, rfl⟩

/-- Proposition 8.2 applies when the rules are locally sound, even if
many output records have the same outcome. -/
theorem ruleTargets_subset (Q : AdmissibleData R) (sound : LocallySound R Q) :
    ruleTargets R outcome ⊆ targets (Q S.outputType) outcome := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a.eval, a.admissible Q sound, rfl⟩

/-- On the full image of Chapter 8 outputs one can test sufficiency
on all evaluable expressions with no injectivity premise on their outcomes. -/
theorem visible_ruleTargets_iff (r : X → O) (e : X → Z) :
    Visible ((ruleTargets R outcome).restrict r) ((ruleTargets R outcome).restrict e) ↔
      Query.Sufficient (fun a : RuleCandidate R S.outputType => r (outcome a.eval))
        (fun a => e (outcome a.eval)) := by
  rw [visible_iff]
  constructor
  · intro h a b hab
    exact @h ⟨_, a.eval, ⟨a, rfl⟩, rfl⟩ ⟨_, b.eval, ⟨b, rfl⟩, rfl⟩ hab
  · rintro h ⟨_, _, ⟨a, rfl⟩, rfl⟩ ⟨_, _, ⟨b, rfl⟩, rfl⟩ hab
    exact @h a b hab

end SHIGURE.LocalVisibility
