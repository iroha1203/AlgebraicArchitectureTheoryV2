import Formal.SHIGURE.Part6.OverwritePareto.Network.Independent
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity
import Mathlib.Data.ZMod.Basic

/-! # Exact admissible outputs on the two independent faces of Example 21.33

## Implementation notes

Definition 21.31 requires testing every subset of the permission set.
Use the original edge names as the indices of the coefficients. Thus
the two scopes have a common output type, and the same failure answer
can be checked again after the first edge is made available.
-/

namespace SHIGURE.Ariadne.Overwrite.Independent
open Network SHIGURE.Overwrite
open scoped SHIGURE.Ariadne.Overwrite

/-- The signed defects in Example 21.33, computed after writing the
first operation and leaving the second unchanged. -/
theorem residuals {R : Type*} [CommRing R] (t : R) (a : ↥first → R) :
    let δ := signedDefect (data R).M cells ((data R).shiftsAfter first a t) ((data R).comparisons t)
    δ false = a fv - 1 ∧ δ true = t := by
  intro δ
  constructor
  · change -1 + 0 + ((0 + (data R).shiftsAfter first a t f) - 0) = _
    rw [add_zero, zero_add, sub_zero, (data R).shiftsAfter_mem first a t f fv.property,
      add_comm, sub_eq_add_neg]
    rfl
  · change 0 + 0 + ((0 + (data R).shiftsAfter first a t g) - 0) = _
    rw [zero_add, zero_add, zero_add, sub_zero,
      (data R).shiftsAfter_out first a t g (by decide), initial_g]

local notation "F" => ZMod 2
local notation "Values" => (fun K : Finset (Edge Unit) => K → F)
local notation "law" => (fun (K : Finset (Edge Unit)) (t : F) (a : K → F) =>
  Primitives.Laws (data F) K a t)

/-- Decode the second-edge reading into a permitted pair or the
failure symbol. The successful output writes only the first edge. -/
def answer (t : F) : Choice.Output Values :=
  if t = 0 then some ⟨first, fun _ => 1⟩ else none

/-- Example 21.33. The first input requires a change to the first edge. -/
theorem answer_zero : answer 0 = some ⟨first, fun _ => 1⟩ := if_pos rfl

/-- Example 21.33. The second input still has the unalterable second defect. -/
theorem answer_one : answer 1 = none := if_neg one_ne_zero

/-- No permissible choice can solve the first face in the empty scope. -/
theorem solv_noneSet : Choice.solv (V := Values) law noneSet = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨K, hK, a, ha⟩
  have he : K = noneSet := Finset.Subset.antisymm hK (Finset.empty_subset K)
  subst K
  exact zero_ne_one ((none_iff F a t).mp ha).1

/-- Even the empty vector would assert success. In the empty scope
only the distinct failure symbol is valid. -/
theorem valid_noneSet_iff (t : F) (z : Choice.Output Values) :
    Choice.valid law noneSet t z ↔ z = none := by
  cases z with
  | none => rw [Choice.valid_none, solv_noneSet]; exact iff_of_true (Set.notMem_empty t) rfl
  | some r =>
    refine iff_of_false (fun h => ?_) (fun h => by cases h)
    have ht := Choice.solv_iff_some.mpr (Exists.intro r h)
    rw [solv_noneSet] at ht
    exact Set.notMem_empty t ht

/-- Both subsets of the larger scope are tested. The unique possible
success chooses the first edge, sets it to one, and requires input zero. -/
theorem first_success_iff (t : F) (r : Sigma Values) :
    Choice.valid law first t (some r) ↔ t = 0 ∧ r = ⟨first, fun _ => 1⟩ := by
  constructor
  · obtain ⟨K, a⟩ := r
    intro h
    obtain ⟨hK, ha⟩ := Choice.valid_some.mp h
    rcases subset_first hK with rfl | rfl
    · exact (zero_ne_one ((none_iff F a t).mp ha).1).elim
    · obtain ⟨hf, ht⟩ := (first_iff F a t).mp ha
      have he : a = fun _ => 1 := by
        funext e
        have ef : e = fv := Subtype.ext (Finset.mem_singleton.mp e.property)
        rw [ef, hf]
      exact ⟨ht, by rw [he]⟩
  · rintro ⟨rfl, rfl⟩
    exact Choice.valid_some.mpr ⟨le_rfl, (first_iff F _ _).mpr ⟨rfl, rfl⟩⟩

/-- The first-edge permission strictly enlarges solvability to the
singleton zero, leaving the second input insoluble. -/
theorem solv_first : Choice.solv (V := Values) law first = {0} := by
  ext t
  rw [Choice.solv_iff_some, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ((first_success_iff t r).mp hr).1
  · exact fun ht => ⟨_, (first_success_iff t _).mpr ⟨ht, rfl⟩⟩

/-- Example 21.33. This decoder returns exactly the sole valid answer
at each input, testing impossibility over the entire scope. -/
theorem valid_first_iff (t : F) (z : Choice.Output Values) :
    Choice.valid law first t z ↔ z = answer t := by
  cases z with
  | none =>
    rw [Choice.valid_none, solv_first, Set.mem_singleton_iff]
    by_cases h : t = 0 <;> simp [answer, h]
  | some r =>
    rw [first_success_iff]
    by_cases h : t = 0 <;> simp [answer, h]

end SHIGURE.Ariadne.Overwrite.Independent
