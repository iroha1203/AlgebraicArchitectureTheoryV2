import Formal.SHIGURE.Part4.Ariadne.NetworkCountReflection
import Formal.SHIGURE.Part4.Ariadne.NetworkCountStraight

/-! # Numbers of repairs and isomorphism classes in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- The table reads scope columns in the order of the text. -/
def columns (n : Set design.Candidate → ℕ) :=
  (n ∅, n {b}, n {c}, n Set.univ)

/-- Count objects of the actual repair groupoid. -/
def counts (reflect : Bool) (x y : F) :=
  columns fun S => Nat.card (Repairs reflect x y S)

/-- Count the corresponding quotient by isomorphism. -/
def classes (reflect : Bool) (x y : F) :=
  columns fun S => Nat.card (Components (diagram reflect x y) design S)

variable (reflect : Bool) (x y : F)

/-- All entries are finite even before passing to isomorphism classes. -/
theorem finite_repairs (S : Set design.Candidate) : Finite (Repairs reflect x y S) :=
  Finite.of_injective _ (answers reflect x y S).injective

/-- The same table applies to isomorphism classes at every input. -/
theorem class_table : classes reflect x y = counts reflect x y :=
  congrArg columns (funext fun S => Nat.card_congr (componentsEquiv reflect x y S))

/-- The first column distinguishes disagreement from agreement. -/
theorem first_count :
    Nat.card (Repairs true x y ∅) = if y - x = 0 then 3 else 0 := by
  rw [Nat.card_congr (answers true x y ∅)]
  split
  next h => rw [Nat.card_congr (reflectedNone x y h), Nat.card_eq_fintype_card, ZMod.card]
  next h =>
      letI : IsEmpty (Answers true x y ∅) := ⟨fun q => h (none_input x y q)⟩
      simp

/-- All nine possible inputs of the original network. -/
theorem original_counts :
    counts true x y = ((if y - x = 0 then 3 else 0), 3, 3, 9) := by
  dsimp only [counts, columns]
  rw [first_count, Nat.card_congr ((answers true x y {b}).trans (reflectedB x y)),
    Nat.card_congr ((answers true x y {c}).trans (reflectedC x y)),
    Nat.card_congr ((answers true x y Set.univ).trans (reflectedAll x y))]
  simp [F, Nat.card_eq_fintype_card, ZMod.card]

/-- Changing the linear part of a gives a different first column,
even when the input was already consistent. -/
theorem changed_counts :
    counts false x y = (1,3,3,9) := by
  dsimp only [counts, columns]
  rw [Nat.card_congr ((answers false x y ∅).trans (straightNone x y)),
    Nat.card_congr ((answers false x y {b}).trans (straightB x y)),
    Nat.card_congr ((answers false x y {c}).trans (straightC x y)),
    Nat.card_congr ((answers false x y Set.univ).trans (straightAll x y))]
  simp [F, Nat.card_eq_fintype_card, ZMod.card]

end SHIGURE.Ariadne.Network
