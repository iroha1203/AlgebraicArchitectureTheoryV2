import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTables

/-!
# The two one-operation systems of Example 23.11

On the standard free sheaf the operation moves each named coordinate to
the next. At the last coordinate it either kills the state or sends it
back to the first coordinate. The input and observation are fixed.

## Implementation notes

The positive rank is written as `n + 1`. Indexing the standard coordinates
by `Fin (n + 1)` includes the rank-one case without exception. The maps
are morphisms of sheaves on the test scheme, so the calculations also
apply over all nonreduced affine bases.
-/

namespace SHIGURE.MinimalScheme.ShiftRegister

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

/-- One sort in the universe of the test scheme. -/
abbrev Point := ULift.{u} Unit

/-- The unique operation, a loop on this sort. -/
abbrev Loop (_ _ : Point.{u}) := Point.{u}

/-- One input and one output. -/
def ports (_ : Point.{u}) := 1

/-- The prescribed positive rank. -/
def ranks (n : ℕ) (_ : Point.{u}) := n + 1

/-- Iteration as a typed word with the specified endpoints. -/
def iterate (s : Point.{u}) : ℕ → Word Loop s s
  | 0 => .nil s
  | m + 1 => .snoc (iterate s m) ⟨()⟩

/-- The number of operations counts the iterations exactly. -/
theorem iterate_length (s : Point.{u}) (m : ℕ) : (iterate s m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (iterate s m).length + 1 = m + 1
    rw [ih]

variable (X : Scheme.{u}) {r : ℕ}

/-- The input line placed in a named coordinate. -/
def insert (j : Fin r) : freeModule X 1 ⟶ freeModule X r :=
  Sigma.desc (fun _ : ULift.{u} (Fin 1) =>
    SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin r)))

/-- Assemble a morphism from its columns, including rank zero. -/
def columns {M : X.Modules} (f : Fin r → (freeModule X 1 ⟶ M)) : freeModule X r ⟶ M :=
  Sigma.desc (fun j : ULift.{u} (Fin r) =>
    SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨0⟩ : ULift.{u} (Fin 1)) ≫ f j.down)

/-- Reading a specified column recovers the original map out of the line. -/
theorem insert_columns {M : X.Modules} (f : Fin r → (freeModule X 1 ⟶ M)) (j : Fin r) :
    insert X j ≫ columns X f = f j := by
  apply Sigma.hom_ext (C := X.Modules)
  intro a
  have ha : a = (⟨0⟩ : ULift.{u} (Fin 1)) := Subsingleton.elim _ _
  subst a
  simp only [insert, columns, SheafOfModules.ιFree, Sigma.ι_desc_assoc, Sigma.ι_desc]

/-- The standard coordinate lines jointly detect all maps out of the state sheaf. -/
theorem insert_ext {M : X.Modules} {f g : freeModule X r ⟶ M}
    (h : ∀ j, insert X j ≫ f = insert X j ≫ g) : f = g := by
  apply Sigma.hom_ext (C := X.Modules)
  intro j
  have hh := congrArg (fun k => SheafOfModules.ιFree (R := X.ringCatSheaf)
    (⟨0⟩ : ULift.{u} (Fin 1)) ≫ k) (h j.down)
  simpa only [insert, SheafOfModules.ιFree, Sigma.ι_desc_assoc] using hh

/-- Projection onto the named coordinate. -/
def read (i : Fin r) : freeModule X r ⟶ freeModule X 1 :=
  columns X fun j => if j = i then 𝟙 _ else 0

/-- Standard input and output coordinates pair by the Kronecker delta. -/
theorem insert_read (i j : Fin r) :
    insert X i ≫ read X j = if i = j then 𝟙 _ else 0 :=
  insert_columns X _ i

/-- The two choices for the last column are indexed by the Boolean parameter. -/
def advance (n : ℕ) (cycle : Bool) : freeModule X (n + 1) ⟶ freeModule X (n + 1) :=
  columns X fun j =>
    if hj : j.val < n then insert X (⟨j.val + 1, by omega⟩ : Fin (n + 1))
    else if cycle then insert X (0 : Fin (n + 1)) else 0

/-- The full transition table on the standard basis. -/
theorem insert_advance (n : ℕ) (cycle : Bool) (j : Fin (n + 1)) :
    insert X j ≫ advance X n cycle =
      if hj : j.val < n then insert X (⟨j.val + 1, by omega⟩ : Fin (n + 1))
      else if cycle then insert X (0 : Fin (n + 1)) else 0 :=
  insert_columns X _ j

/-- The actual one-sort system of Example 23.11. -/
def system (n : ℕ) (cycle : Bool) : LinearSystem X Loop ports ports where
  carrier _ := freeModule X (n + 1)
  input _ := insert X (0 : Fin (n + 1))
  operation _ := advance X n cycle
  observe _ := read X (Fin.last n)

/-- At rank one the two empty-word observations are both identity. -/
theorem line_empty (cycle : Bool) (s : Point.{u}) :
    publicWord (system X 0 cycle) (.nil s) = 𝟙 (freeModule X 1) := by
  rw [publicWord, evaluate_nil, Category.id_comp]
  exact (insert_read X (0 : Fin 1) (Fin.last 0)).trans (if_pos rfl)

/-- The first operation on the rank-one system already gives a zero and
an identity answer respectively. -/
theorem line_first (s : Point.{u}) :
    publicWord (system X 0 false) (iterate s 1) = 0 ∧
      publicWord (system X 0 true) (iterate s 1) = 𝟙 (freeModule X 1) := by
  constructor <;>
    simp only [publicWord, iterate, evaluate_snoc, evaluate_nil, Category.id_comp, system,
      ← Category.assoc, insert_advance, Nat.not_lt_zero, ↓reduceDIte, Bool.false_eq_true,
      if_false, zero_comp, if_true, insert_read]
  exact if_pos rfl

variable (n : ℕ) (cycle : Bool) {s t : Point.{u}}

/-- Before encountering the final column, the successive input states
are exactly the ordered standard basis. -/
theorem reach_short (w : Word Loop s t) (h : w.length ≤ n) :
    insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) w =
      insert X (⟨w.length, by omega⟩ : Fin (n + 1)) := by
  induction w with
  | nil => exact Category.comp_id _
  | snoc w e ih =>
    change w.length + 1 ≤ n at h
    rw [evaluate_snoc, ← Category.assoc, ih (by omega)]
    change insert X (⟨w.length, by omega⟩ : Fin (n + 1)) ≫ advance X n cycle = _
    rw [insert_advance, dif_pos (show w.length < n by omega)]
    rfl

/-- The second traversal starts from zero for the nilpotent shift and
from the first standard vector for the cyclic shift. -/
theorem reach_long (w : Word Loop s t) (h : n < w.length) (hl : w.length ≤ 2 * n + 1) :
    insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) w =
      if cycle then insert X (⟨w.length - (n + 1), by omega⟩ : Fin (n + 1)) else 0 := by
  induction w with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | snoc w e ih =>
    change n < w.length + 1 at h
    change w.length + 1 ≤ 2 * n + 1 at hl
    rw [evaluate_snoc, ← Category.assoc]
    change (insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) w) ≫ advance X n cycle =
      if cycle then insert X (⟨w.length + 1 - (n + 1), by omega⟩ : Fin (n + 1)) else 0
    by_cases hw : w.length ≤ n
    · rw [reach_short X n cycle w hw, insert_advance, dif_neg (show ¬ w.length < n by omega)]
      split
      · congr 1
        apply Fin.ext
        change 0 = w.length + 1 - (n + 1)
        omega
      · rfl
    · rw [ih (by omega) (by omega)]
      split
      · rw [insert_advance, dif_pos (show w.length - (n + 1) < n by omega)]
        congr 1
        apply Fin.ext
        change w.length - (n + 1) + 1 = w.length + 1 - (n + 1)
        omega
      · exact zero_comp

/-- Every typed word of length at most twice the last index has the same
public map for the two systems. The unique earlier pulse occurs at length n. -/
theorem public_short (w : Word Loop s t) (h : w.length ≤ 2 * n) :
    publicWord (system X n cycle) w =
      if w.length = n then 𝟙 (freeModule X 1) else 0 := by
  change insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) w ≫
    read X (Fin.last n) = _
  rw [← Category.assoc]
  by_cases hw : w.length ≤ n
  · rw [reach_short X n cycle w hw, insert_read]
    simp only [Fin.ext_iff, Fin.val_last]
  · rw [reach_long X n cycle w (by omega) (by omega), if_neg (show w.length ≠ n by omega)]
    split
    · rw [insert_read, if_neg]
      intro hj
      have hh := congrArg Fin.val hj
      change w.length - (n + 1) = n at hh
      omega
    · exact zero_comp

/-- At length twice the rank minus one the two maps separate. -/
theorem public_last (w : Word Loop s t) (h : w.length = 2 * n + 1) :
    publicWord (system X n cycle) w =
      if cycle then 𝟙 (freeModule X 1) else 0 := by
  change insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) w ≫
    read X (Fin.last n) = _
  rw [← Category.assoc, reach_long X n cycle w (by omega) h.le]
  split
  · rw [insert_read, if_pos]
    apply Fin.ext
    change w.length - (n + 1) = n
    omega
  · exact zero_comp

/-- The observation rows through the first traversal are the reverse
standard dual basis. Test on each reachable input state and concatenate. -/
theorem observe_short (w : Word Loop s t) (h : w.length ≤ n) :
    evaluate (system X n cycle) w ≫ read X (Fin.last n) =
      read X (⟨n - w.length, by omega⟩ : Fin (n + 1)) := by
  apply insert_ext
  intro j
  let v := iterate s j.val
  have hv : v.length = j.val := iterate_length _ _
  have hreach : insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) v = insert X j := by
    rw [reach_short X n cycle v (by omega)]
    exact congrArg (insert X) (Fin.ext hv)
  have hf := public_short X n cycle (v.append w) (by rw [Word.length_append]; omega)
  rw [Word.length_append, hv] at hf
  change insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) (v.append w) ≫
    read X (Fin.last n) = _ at hf
  rw [evaluate_append, Category.assoc, ← Category.assoc, hreach] at hf
  rw [hf, insert_read]
  simp only [Fin.ext_iff, show j.val + w.length = n ↔ j.val = n - w.length by omega]


end

end SHIGURE.MinimalScheme.ShiftRegister
