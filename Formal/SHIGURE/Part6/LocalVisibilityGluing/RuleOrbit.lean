import Formal.SHIGURE.Part6.LocalVisibilityGluing.PartialReadings

/-! # Admissible rule applications at one fixed source

Setting 20.18, Definition 8.1 and Proposition 8.2.

## Implementation notes

We first take a subset of the concrete output records and then the image
of their target function. The independent semantic predicate may reject an
evaluable expression. Under local soundness this test becomes redundant,
while the fixed source restriction remains necessary. Neither the public
reading nor the evaluation needs an extension outside the reached objects.
-/

namespace SHIGURE.LocalVisibility

open ConstrainedChanges

universe u v a x o z

variable {A : Type a} {X : Type x} {O : Type o} {Z : Type z}

/-- The projection from the selected records to their actual image. -/
def reached (H : Set A) (f : A → X) (t : H) : targets H f :=
  ⟨f t.val, t.val, t.property, rfl⟩

/-- The record only contributes its target. -/
@[simp]
theorem reached_val (H : Set A) (f : A → X) (t : H) :
    (reached H f t).val = f t.val := rfl

/-- Every point of the orbit has a preimage, also when several records
contribute the same point. -/
theorem reached_surjective (H : Set A) (f : A → X) :
    Function.Surjective (reached H f) := by
  rintro ⟨_, t, ht, rfl⟩
  exact ⟨⟨t, ht⟩, rfl⟩

/-- The test on records equals the test on their image, including an
empty image and an empty set of evaluations. -/
theorem visible_reached_iff (H : Set A) (f : A → X)
    (r : targets H f → O) (e : targets H f → Z) :
    Visible r e ↔ Visible (r ∘ reached H f) (e ∘ reached H f) := by
  rw [visible_iff, visible_iff]
  constructor
  · intro h i j he
    exact @h (reached H f i) (reached H f j) he
  · intro h x y he
    obtain ⟨i, rfl⟩ := reached_surjective H f x
    obtain ⟨j, rfl⟩ := reached_surjective H f y
    exact @h i j he

variable {S : RuleShape.{u}} (R : RuleData.{u,v} S) (Q : AdmissibleData R)
  (src dst : R.Data S.outputType → X) (base : X)

/-- Setting 20.18. The output must be admissible, start at the base and
actually arise by evaluating a closed rule application. -/
def applications : Set (R.Data S.outputType) :=
  {y | y ∈ Q S.outputType ∧ src y = base ∧
    ∃ a : RuleExpr R S.outputType, RuleEvaluates a y}

/-- Membership in the fixed family expressed with Chapter 8 candidates. -/
theorem mem_applications (y : R.Data S.outputType) :
    y ∈ applications R Q src base ↔ y ∈ Q S.outputType ∧ src y = base ∧
      ∃ a : RuleCandidate R S.outputType, a.eval = y := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, ha⟩
    let c : RuleCandidate R S.outputType := ⟨a, y, ha⟩
    exact ⟨c, (c.eval_eq_iff y).mpr ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.evaluates⟩

/-- The set of objects obtained by the allowed rules from the chosen base. -/
def ruleOrbit : Set X := targets (applications R Q src base) dst

/-- The orbit forgets both the output record and the generating expression. -/
theorem mem_ruleOrbit (x : X) :
    x ∈ ruleOrbit R Q src dst base ↔
      ∃ y, y ∈ Q S.outputType ∧ src y = base ∧ dst y = x ∧
        ∃ a : RuleExpr R S.outputType, RuleEvaluates a y := by
  constructor
  · rintro ⟨y, ⟨hy, hs, he⟩, ht⟩
    exact ⟨y, hy, hs, ht, he⟩
  · rintro ⟨y, hy, hs, ht, he⟩
    exact ⟨y, ⟨hy, hs, he⟩, ht⟩

/-- Local soundness in Proposition 8.2 discharges admissibility, leaving
the source and target tests on actual candidates. -/
theorem mem_ruleOrbit_of_sound (sound : LocallySound R Q) (x : X) :
    x ∈ ruleOrbit R Q src dst base ↔
      ∃ a : RuleCandidate R S.outputType, src a.eval = base ∧ dst a.eval = x := by
  constructor
  · rintro ⟨y, hy, ht⟩
    obtain ⟨_, hs, a, rfl⟩ := (mem_applications R Q src base y).mp hy
    exact ⟨a, hs, ht⟩
  · rintro ⟨a, hs, ht⟩
    exact ⟨a.eval, ⟨a.admissible Q sound, hs, a.val, a.evaluates⟩, ht⟩

/-- Setting 20.18. Pulling readings on reached objects back to all
admissible applications from this base preserves and reflects visibility. -/
theorem visible_ruleOrbit_iff (r : ruleOrbit R Q src dst base → O)
    (e : ruleOrbit R Q src dst base → Z) :
    Visible r e ↔ Visible (r ∘ reached (applications R Q src base) dst)
      (e ∘ reached (applications R Q src base) dst) :=
  visible_reached_iff _ _ r e

end SHIGURE.LocalVisibility
