import Formal.SHIGURE.Part4.Ariadne.ParallelRepairGlobal
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.SetTheory.Cardinal.Finite

/-! # Isomorphism classes and the four global counts in Example 11.18

## Implementation notes

Fixing both vertices determines every reidentification. The inverse of the
component projection uses the uniqueness of the actual repair, so it also
works on the two empty entries of the table.
-/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open CategoryTheory

variable (v : Bool → F)

/-- Example 11.18. Each vertex component of an actual reidentification
is fixed by Definition 11.4. -/
theorem hom_subsingleton (A B : Repairs v) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  exact Reident.ext fun x => (f.fixed x trivial).trans (g.fixed x trivial).symm

/-- The identity is the only automorphism of any existing repair. -/
def uniqueAut (A : Repairs v) : Unique (Aut A) where
  default := 1
  uniq f := Aut.ext ((hom_subsingleton v A A).allEq f.hom _)

/-- The isomorphism classes in (11.5) retain the entire set of objects
for each pair of prescribed shifts in Example 11.18. -/
def componentsEquiv : Components (diagram v) design ∅ ≃ Repairs v where
  toFun := Quotient.lift id fun A B _ => (repairs_subsingleton v).allEq A B
  invFun := Repair.component
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

/-- Example 11.18. Each off-diagonal input has an empty repair groupoid,
while a diagonal input has exactly one object. -/
theorem repair_count :
    Nat.card (Repairs v) = if v false = v true then 1 else 0 := by
  split
  next h => exact Nat.card_eq_one_iff_unique.mpr ⟨repairs_subsingleton v, (solvable v).mpr h⟩
  next h =>
    letI : IsEmpty (Repairs v) := ⟨fun A => h ((solvable v).mp ⟨A⟩)⟩
    exact Nat.card_of_isEmpty

/-- Evaluate an input-dependent count in the row order of Example 11.18. -/
def entries (n : (Bool → F) → ℕ) :=
  (n (inputs 0 0), n (inputs 0 1), n (inputs 1 0), n (inputs 1 1))

/-- Example 11.18. Both columns count the actual groupoid of Definition 11.4,
before and after identifying isomorphic objects. -/
theorem count_table :
    entries (fun w => Nat.card (Repairs w)) = (1,0,0,1) ∧
    entries (fun w => Nat.card (Components (diagram w) design ∅)) = (1,0,0,1) := by
  have hc : (fun w => Nat.card (Components (diagram w) design ∅)) =
      fun w => Nat.card (Repairs w) := funext fun w => Nat.card_congr (componentsEquiv w)
  rw [hc, and_self]
  simp [entries, repair_count, inputs]

end SHIGURE.Ariadne.ParallelEdges
