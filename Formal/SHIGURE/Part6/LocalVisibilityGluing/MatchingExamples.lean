import Formal.SHIGURE.Part6.LocalVisibilityGluing.Gluing
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Bool.Basic

/-! # A visible residual with a false public match

Example 20.23 on an arbitrary field.

## Implementation notes

Both patches contain both coordinates. We instantiate the actual
coordinate restrictions of Construction 20.21 so the failure concerns
the gluing map itself. The two possible extra readings are indexed by the
coordinate read, which allows a single proof covering either choice.
-/

namespace SHIGURE.LocalVisibility.Examples.Sum

universe u
variable (K : Type u)

/-- The two patches of Example 20.23 both contain the entire plane. -/
def patches (_ : Bool) : Set Bool := Set.univ

/-- All points are candidates before the local Law is imposed. -/
def rules : Rules (fun _ : Bool => K) (fun _ : Bool => Empty) where
  support _ a := a.elim
  test _ a := a.elim

/-- Every assigned primitive support is contained in its patch. -/
theorem inside : ∀ i a, (rules K).support i a ⊆ patches i :=
  fun _ _ => Set.subset_univ _

/-- Coordinate candidates used for the two copies of the plane. -/
abbrev X (i : Bool) := (rules K).candidates patches (inside K) i

/-- The shared plane in Example 20.23. -/
abbrev W (d : Pair Bool) := Overlap (fun _ => K) patches d

/-- Actual shared restrictions from Construction 20.21. -/
abbrev S := (rules K).shared patches (inside K)

/-- Coordinates of a candidate on a patch. -/
def coord (j i : Bool) (x : X K i) : K := x.val ⟨j, trivial⟩

/-- Coordinates of a point in the overlap. -/
def part (j : Bool) (d : Pair Bool) (w : W K d) : K := w ⟨j, trivial, trivial⟩

variable [Field K]

/-- The full Law residual and initial local reading in Example 20.23. -/
def total (i : Bool) (x : X K i) : K := coord K false i x + coord K true i x

/-- The compressed reading on the shared plane. -/
def sum (d : Pair Bool) (w : W K d) : K := part K false d w + part K true d w

/-- Each Law requires a zero residual. -/
def F (i : Bool) : Set (X K i) := lawful (total K) (fun _ => {0}) i

/-- Reading the sum suffices for the full local residual, even away from
the local solution sets. -/
theorem visible (i : Bool) : Visible (total K i) (total K i) := ⟨Subtype.val, rfl⟩

/-- The same public reading is available at both endpoints. -/
theorem available : (S K).Available (total K) (sum K) :=
  fun _ => ⟨id, id, rfl, rfl⟩

/-- The two local solutions in Example 20.23, with the first coordinate
as a parameter and the second equal to its negative. -/
def solution (i : Bool) (t : K) : F K i :=
  ⟨⟨fun v => if v.val then -t else t, fun a => a.elim⟩, add_neg_cancel t⟩

/-- The first patch takes `(0,0)` and the second takes `(1,-1)`. -/
def pair (i : Bool) : F K i := solution K i (if i then 1 else 0)

/-- Coordinates of the explicit counterexample, including characteristic two. -/
theorem pair_values :
    (coord K false false (pair K false).val, coord K true false (pair K false).val) = (0, 0) ∧
    (coord K false true (pair K true).val, coord K true true (pair K true).val) = (1, -1) := by
  change ((0, -(0 : K)) = (0, 0) ∧ ((1, -1) : K × K) = (1, -1))
  rw [neg_zero]
  exact ⟨rfl, rfl⟩

/-- Both members of the exhibited pair have the same public residual zero. -/
theorem pair_zero (i : Bool) : total K i (pair K i).val = 0 := (pair K i).property

/-- The exhibited family passes public matching. -/
theorem pair_published : pair K ∈ (S K).published (F K) (sum K) :=
  fun d => (pair_zero K d.val.1).trans (pair_zero K d.val.2).symm

/-- The first coordinates in Example 20.23 disagree on the actual overlap. -/
theorem pair_not_actual : pair K ∉ (S K).actual (F K) := by
  intro h
  have he := h ⟨(false, true), by decide⟩
  exact zero_ne_one (α := K) (congrFun he ⟨false, trivial, trivial⟩)

/-- The spurious public match in Example 20.23 cannot be glued. -/
theorem pair_not_gluable :
    ¬ ∃ x, (rules K).restrictions patches (inside K) (F K) x = pair K := by
  rintro ⟨x, hx⟩
  apply pair_not_actual K
  rw [← hx]
  exact (rules K).restrictions_actual patches (inside K) (F K) x

/-- The initial public matching is not faithful. -/
theorem sum_not_faithful : ¬ (S K).Faithful (F K) (sum K) :=
  fun h => pair_not_actual K (((S K).faithful_iff _ _).mp h _ (pair_published K))

/-- The supplemented shared reading is computed from the augmented local
reading at both endpoints for either choice of component. -/
theorem available_extra (j : Bool) :
    (S K).Available (fun i x => (total K i x, coord K j i x))
      (fun d w => (sum K d w, part K j d w)) :=
  (available K).append (show (S K).Available (coord K j) (part K j) from
    fun _ => ⟨id, id, rfl, rfl⟩)

/-- Recovering the other coordinate from the sum and one additional
component, for both choices in Example 20.23. -/
theorem recover (j : Bool) (d : Pair Bool) (w : W K d) :
    sum K d w - part K j d w = part K (!j) d w := by
  cases j
  · exact add_sub_cancel_left _ _
  · exact add_sub_cancel_right _ _

/-- Either appended coordinate makes the shared reading injective on the
entire plane. -/
theorem extra_injective (j : Bool) (d : Pair Bool) :
    Function.Injective (fun w : W K d => (sum K d w, part K j d w)) := by
  intro w w' h
  have hsum : sum K d w = sum K d w' := congrArg Prod.fst h
  have hj : part K j d w = part K j d w' := congrArg Prod.snd h
  have ho : part K (!j) d w = part K (!j) d w' := by
    rw [← recover, ← recover, hsum, hj]
  funext v
  obtain ⟨v, hv⟩ := v
  cases j <;> cases v
  · exact hj
  · exact ho
  · exact ho
  · exact hj

/-- Example 20.23. With either single addition, public matching is faithful. -/
theorem extra_faithful (j : Bool) :
    (S K).Faithful (F K) (fun d w => (sum K d w, part K j d w)) :=
  (S K).faithful_of_injective _ _ (extra_injective K j)

/-- The supplemented local readings also retain visibility of each Law. -/
theorem extra_visible (j i : Bool) :
    Visible (fun x => (total K i x, coord K j i x)) (total K i) :=
  (visible K i).refine fun _ _ h => congrArg Prod.fst h

/-- Actual reconstruction from either sufficient one-component supplement. -/
theorem extra_unique_gluing (j : Bool) :
    ∀ x ∈ (S K).published (F K) (fun d w => (sum K d w, part K j d w)),
      ∃! y, (rules K).restrictions patches (inside K) (F K) y = x :=
  ((rules K).faithful_iff_unique_gluing patches (inside K) (F K)
    (fun _ => ⟨false, trivial⟩) _).mp (extra_faithful K j)

end SHIGURE.LocalVisibility.Examples.Sum
