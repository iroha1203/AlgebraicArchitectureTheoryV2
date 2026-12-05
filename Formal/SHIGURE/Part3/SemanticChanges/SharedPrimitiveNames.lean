import Mathlib.Data.Set.Function

/-! # Literal shared fixed names and independent nonfixed names

Construction 7.5 uses one copy of each fixed name and separate copies of the
nonfixed source and target names. The same construction applies to sorts and
all primitive families, before any arities or semantic preservation equations.

## Implementation notes

The explicit sum of fixed names and two complements displays sharing literally.
Choosing a preimage is used only to classify a name in the fixed image; the
public fixed-name and readback lemmas remove that choice from downstream use.
A disjoint sum of the whole two signatures would duplicate the fixed names.
-/

universe u v w

noncomputable section

namespace SHIGURE.SemanticChanges.SharedPrimitiveNames

variable {A : Type u} {B : Type v} {C : Type w}

/-- Original ambient names outside the specified fixed image. -/
abbrev Nonfixed (f : A → B) := {b : B // b ∉ Set.range f}

/-- One literal fixed copy with the two independent nonfixed complements. -/
abbrev Shared (f : A → B) (g : A → C) := A ⊕ (Nonfixed f ⊕ Nonfixed g)

/-- Insert an original source name into its fixed or source-only summand. -/
def left (f : A → B) (g : A → C) (b : B) : Shared f g := by
  classical
  exact if h : b ∈ Set.range f then .inl (Classical.choose h)
    else .inr (.inl ⟨b, h⟩)

/-- Insert an original target name into its fixed or target-only summand. -/
def right (f : A → B) (g : A → C) (c : C) : Shared f g := by
  classical
  exact if h : c ∈ Set.range g then .inl (Classical.choose h)
    else .inr (.inr ⟨c, h⟩)

/-- The source view has no value at a target-only name. -/
def readLeft (f : A → B) (g : A → C) : Shared f g → Option B
  | .inl a => some (f a)
  | .inr (.inl b) => some b.val
  | .inr (.inr _) => none

/-- The target view has no value at a source-only name. -/
def readRight (f : A → B) (g : A → C) : Shared f g → Option C
  | .inl a => some (g a)
  | .inr (.inl _) => none
  | .inr (.inr c) => some c.val

/-- Every source name is recovered in full from its literal insertion. -/
theorem readLeft_left (f : A → B) (g : A → C) (b : B) :
    readLeft f g (left f g b) = some b := by
  classical
  unfold left
  split
  · rename_i h
    exact congrArg some (Classical.choose_spec h)
  · rfl

/-- Every independently given target name is also recovered in full. -/
theorem readRight_right (f : A → B) (g : A → C) (c : C) :
    readRight f g (right f g c) = some c := by
  classical
  unfold right
  split
  · rename_i h
    exact congrArg some (Classical.choose_spec h)
  · rfl

/-- No two original source names are identified by insertion. -/
theorem left_injective (f : A → B) (g : A → C) : Function.Injective (left f g) := by
  intro b b' same
  have read := congrArg (readLeft f g) same
  rw [readLeft_left, readLeft_left] at read
  exact Option.some.inj read

/-- No two original target names are identified by insertion. -/
theorem right_injective (f : A → B) (g : A → C) : Function.Injective (right f g) := by
  intro c c' same
  have read := congrArg (readRight f g) same
  rw [readRight_right, readRight_right] at read
  exact Option.some.inj read

/-- The original closed source inclusion selects exactly the shared fixed name. -/
theorem left_fixed (f : A → B) (g : A → C) (hf : Function.Injective f) (a : A) :
    left f g (f a) = Sum.inl a := by
  classical
  unfold left
  rw [dif_pos (show f a ∈ Set.range f from ⟨a, rfl⟩)]
  exact congrArg Sum.inl (hf (Classical.choose_spec (show f a ∈ Set.range f from ⟨a, rfl⟩)))

/-- The independently closed target inclusion selects that same fixed name. -/
theorem right_fixed (f : A → B) (g : A → C) (hg : Function.Injective g) (a : A) :
    right f g (g a) = Sum.inl a := by
  classical
  unfold right
  rw [dif_pos (show g a ∈ Set.range g from ⟨a, rfl⟩)]
  exact congrArg Sum.inl (hg (Classical.choose_spec (show g a ∈ Set.range g from ⟨a, rfl⟩)))

/-- A source-only name remains in its own literal summand. -/
theorem left_nonfixed (f : A → B) (g : A → C) (b : Nonfixed f) :
    left f g b.val = Sum.inr (Sum.inl b) := by
  classical
  simp only [left, dif_neg b.property]

/-- A target-only name remains in the other literal summand. -/
theorem right_nonfixed (f : A → B) (g : A → C) (c : Nonfixed g) :
    right f g c.val = Sum.inr (Sum.inr c) := by
  classical
  simp only [right, dif_neg c.property]

end SHIGURE.SemanticChanges.SharedPrimitiveNames
