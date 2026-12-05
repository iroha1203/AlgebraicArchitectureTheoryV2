import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNames

/-! # Intersections of the literal primitive-name copies

Construction 7.5 shares the fixed primitive names while keeping the two
nonfixed copies independent. For arbitrary name types, the insertion images
meet exactly at a common fixed name. Injectivity is required only when a
specified original fixed name is identified with its literal fixed copy.

The readback API below evaluates each of the three summands directly, so
downstream proofs can use the literal sharing without unfolding the choice
used by either insertion.
-/

universe u v w

namespace SHIGURE.SemanticChanges.SharedPrimitiveNames

variable {A : Type u} {B : Type v} {C : Type w}

/-- Construction 7.5 API: the source view of the literal fixed summand. -/
theorem readLeft_fixed (f : A → B) (g : A → C) (a : A) :
    readLeft f g (Sum.inl a) = some (f a) := rfl

/-- Construction 7.5 API: the target view of the same literal fixed summand. -/
theorem readRight_fixed (f : A → B) (g : A → C) (a : A) :
    readRight f g (Sum.inl a) = some (g a) := rfl

/-- Construction 7.5 API: source-only names retain their original source value. -/
theorem readLeft_source_nonfixed (f : A → B) (g : A → C) (b : Nonfixed f) :
    readLeft f g (Sum.inr (Sum.inl b)) = some b.val := rfl

/-- Construction 7.5 API: source-only names have no target value. -/
theorem readRight_source_nonfixed (f : A → B) (g : A → C) (b : Nonfixed f) :
    readRight f g (Sum.inr (Sum.inl b)) = none := rfl

/-- Construction 7.5 API: target-only names have no source value. -/
theorem readLeft_target_nonfixed (f : A → B) (g : A → C) (c : Nonfixed g) :
    readLeft f g (Sum.inr (Sum.inr c)) = none := rfl

/-- Construction 7.5 API: target-only names retain their original target value. -/
theorem readRight_target_nonfixed (f : A → B) (g : A → C) (c : Nonfixed g) :
    readRight f g (Sum.inr (Sum.inr c)) = some c.val := rfl

/-- Construction 7.5 API: an injective fixed source inclusion composes to the
literal fixed copy, as an equality of functions on all fixed names. -/
theorem left_comp_fixed (f : A → B) (g : A → C) (hf : Function.Injective f) :
    left f g ∘ f = Sum.inl := by
  funext a
  exact left_fixed f g hf a

/-- Construction 7.5 API: the independently injective fixed target inclusion
also composes to the literal fixed copy. -/
theorem right_comp_fixed (f : A → B) (g : A → C) (hg : Function.Injective g) :
    right f g ∘ g = Sum.inl := by
  funext a
  exact right_fixed f g hg a

/-- Construction 7.5's fixed-copy square commutes for the two injective fixed
inclusions; it identifies the copies before any semantic equations are imposed. -/
theorem left_comp_fixed_eq_right_comp_fixed (f : A → B) (g : A → C)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    left f g ∘ f = right f g ∘ g := by
  rw [left_comp_fixed f g hf, right_comp_fixed f g hg]

/-- Construction 7.5 API: source readback characterizes a specified fixed name;
injectivity supplies the converse identification with that literal copy. -/
theorem left_eq_fixed_iff (f : A → B) (g : A → C) (hf : Function.Injective f)
    (b : B) (a : A) : left f g b = Sum.inl a ↔ b = f a := by
  constructor
  · intro same
    have read := congrArg (readLeft f g) same
    rw [readLeft_left, readLeft_fixed] at read
    exact Option.some.inj read
  · intro same
    rw [same, left_fixed f g hf]

/-- Construction 7.5 API: target readback characterizes a specified fixed name;
only the target fixed inclusion is required to be injective here. -/
theorem right_eq_fixed_iff (f : A → B) (g : A → C) (hg : Function.Injective g)
    (c : C) (a : A) : right f g c = Sum.inl a ↔ c = g a := by
  constructor
  · intro same
    have read := congrArg (readRight f g) same
    rw [readRight_right, readRight_fixed] at read
    exact Option.some.inj read
  · intro same
    rw [same, right_fixed f g hg]

/-- Construction 7.5 API: a fixed source name is visible from the target side
through the shared copy; the source fixed inclusion is injective. -/
theorem readRight_left_fixed (f : A → B) (g : A → C)
    (hf : Function.Injective f) (a : A) :
    readRight f g (left f g (f a)) = some (g a) := by
  rw [left_fixed f g hf, readRight_fixed]

/-- Construction 7.5 API: a fixed target name is visible from the source side
through the shared copy; the target fixed inclusion is injective. -/
theorem readLeft_right_fixed (f : A → B) (g : A → C)
    (hg : Function.Injective g) (a : A) :
    readLeft f g (right f g (g a)) = some (f a) := by
  rw [right_fixed f g hg, readLeft_fixed]

/-- Construction 7.5 API: inserting a source-only name gives no target readback. -/
theorem readRight_left_nonfixed (f : A → B) (g : A → C) (b : Nonfixed f) :
    readRight f g (left f g b.val) = none := by
  rw [left_nonfixed, readRight_source_nonfixed]

/-- Construction 7.5 API: inserting a target-only name gives no source readback. -/
theorem readLeft_right_nonfixed (f : A → B) (g : A → C) (c : Nonfixed g) :
    readLeft f g (right f g c.val) = none := by
  rw [right_nonfixed, readLeft_target_nonfixed]

/-- Construction 7.5 API: every source-only insertion is disjoint from the
whole target image, without any injectivity assumption on the fixed maps. -/
theorem left_nonfixed_ne_right (f : A → B) (g : A → C)
    (b : Nonfixed f) (c : C) : left f g b.val ≠ right f g c := by
  intro same
  have read := congrArg (readRight f g) same
  rw [readRight_left_nonfixed, readRight_right] at read
  cases read

/-- Construction 7.5 API: every target-only insertion is disjoint from the
whole source image, again without fixed-map injectivity assumptions. -/
theorem left_ne_right_nonfixed (f : A → B) (g : A → C)
    (b : B) (c : Nonfixed g) : left f g b ≠ right f g c.val := by
  intro same
  have read := congrArg (readLeft f g) same
  rw [readLeft_left, readLeft_right_nonfixed] at read
  cases read

/-- Construction 7.5 API: the two nonfixed literal summands are disjoint,
as witnessed directly by the distinct constructors of their inner sum. -/
theorem left_nonfixed_ne_right_nonfixed (f : A → B) (g : A → C)
    (b : Nonfixed f) (c : Nonfixed g) : left f g b.val ≠ right f g c.val := by
  rw [left_nonfixed, right_nonfixed]
  intro same
  exact Sum.inl_ne_inr (Sum.inr.inj same)

/-- Construction 7.5: two original names have the same literal insertion
exactly when both come from one fixed name. The two fixed inclusions are
injective, with no finiteness, inhabitation, or equality-decision input. -/
theorem left_eq_right_iff (f : A → B) (g : A → C)
    (hf : Function.Injective f) (hg : Function.Injective g) (b : B) (c : C) :
    left f g b = right f g c ↔ ∃ a : A, f a = b ∧ g a = c := by
  classical
  constructor
  · intro same
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, ha⟩ := hb
      have fixed : left f g b = Sum.inl a := by
        rw [← ha, left_fixed f g hf]
      have read := congrArg (readRight f g) (fixed.symm.trans same)
      rw [readRight_fixed, readRight_right] at read
      exact ⟨a, ha, Option.some.inj read⟩
    · exact False.elim (left_nonfixed_ne_right f g ⟨b, hb⟩ c same)
  · rintro ⟨a, rfl, rfl⟩
    rw [left_fixed f g hf, right_fixed f g hg]

end SHIGURE.SemanticChanges.SharedPrimitiveNames
