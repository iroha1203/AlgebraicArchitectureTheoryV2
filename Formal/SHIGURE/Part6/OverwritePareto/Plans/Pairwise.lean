import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity

/-! # Pairwise tests do not suffice for selectable overwrites

## Implementation notes

The second case of Theorem 21.34 requires simultaneous solution on
a whole observation fiber. Over a nontrivial commutative ring, take
the rows (0,0), (1,0), (0,1). When we overwrite the first edge, the
second edge, or both edges, a common result requires
respectively y, x+y, or x to be constant. Thus any two rows can be
repaired together, but no single repair works on the entire table.
-/

namespace SHIGURE.Ariadne.Overwrite.ThreeRows

open Quiver Network Primitives SHIGURE.Overwrite.Choice Query Query.Decision
open scoped SHIGURE.Ariadne.Overwrite

variable (R : Type*) [CommRing R]

/-- Parallel translations by y and 1+(x+y), with comparison by x. -/
def network : Primitives R (Fin 2 → R) (Fin 1 → R) Parallel.cells where
  M _ := LinearEquiv.refl R _
  t₀ e := if e = f then 0 else 1
  T := LinearMap.pi fun e => LinearMap.pi fun _ =>
    if e = f then LinearMap.proj (1 : Fin 2)
    else (LinearMap.proj (0 : Fin 2) : (Fin 2 → R) →ₗ[R] R) + LinearMap.proj (1 : Fin 2)
  c₀ := 0
  C := LinearMap.pi fun _ => LinearMap.pi fun _ => LinearMap.proj (0 : Fin 2)

/-- Zero followed by the two coordinate vectors. -/
def input (i : Fin 3) : Fin 2 → R := fun j => if i = j.succ then 1 else 0

/-- Output coordinates for the actual set of overwritten edges. -/
abbrev Values (K : Finset (Edge Unit)) := ↥K → Fin 1 → R

/-- The face is tested at every state, after substitution on K. -/
abbrev law (K : Finset (Edge Unit)) (i : Fin 3) (a : Values R K) :=
  (network R).Laws K a (input R i)

/-- Evaluate the two actual shifts of the parallel paths. -/
theorem face_iff (K : Finset (Edge Unit)) (i : Fin 3) (a : Values R K) :
    law R K i a ↔
      input R i 0 + (if h : f ∈ K then a ⟨f,h⟩ 0 else input R i 1) =
        if h : g ∈ K then a ⟨g,h⟩ 0 else 1 + (input R i 0 + input R i 1) := by
  let v := input R i
  let D := network R
  have hf : D.shiftsAfter K a v f 0 = if h : f ∈ K then a ⟨f,h⟩ 0 else v 1 := by
    split
    · rename_i h
      rw [shiftsAfter_mem _ K _ _ f h]
    · rename_i h
      rw [shiftsAfter_out _ K _ _ f h]
      exact zero_add (v 1)
  have hg : D.shiftsAfter K a v g 0 = if h : g ∈ K then a ⟨g,h⟩ 0 else 1 + (v 0 + v 1) := by
    split
    · rename_i h
      rw [shiftsAfter_mem _ K _ _ g h]
    · rename_i h
      rw [shiftsAfter_out _ K _ _ g h]
      rfl
  change (∀ _ : Unit, ∀ z : Fin 1 → R, (0 + (fun _ => v 0)) + (z + D.shiftsAfter K a v f) =
    z + D.shiftsAfter K a v g) ↔ _
  rw [← hf, ← hg]
  constructor
  · intro h
    have e := congrFun (h () 0) 0
    simpa only [zero_add, Pi.add_apply, Pi.zero_apply] using e
  · intro h _ z
    funext j
    rw [Subsingleton.elim j 0, zero_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      add_left_comm, h]

/-- A common solution for every pair, even when the two indices agree.
The chosen subset can be different for each pair. -/
theorem pair (i j : Fin 3) :
    ∃ r, valid (law R) both i (some r) ∧ valid (law R) both j (some r) := by
  have choose (k : Finset (Edge Unit)) (hk : k ⊆ both) (a : Values R k)
      (hi : law R k i a) (hj : law R k j a) :
      ∃ r, valid (law R) both i (some r) ∧ valid (law R) both j (some r) :=
    ⟨⟨k, a⟩, valid_some.mpr ⟨hk, hi⟩, valid_some.mpr ⟨hk, hj⟩⟩
  have cases : (i ≠ 2 ∧ j ≠ 2) ∨ (i ≠ 0 ∧ j ≠ 0) ∨ (i ≠ 1 ∧ j ≠ 1) := by
    exact (by decide : ∀ a b : Fin 3, (a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 0 ∧ b ≠ 0) ∨
      (a ≠ 1 ∧ b ≠ 1)) i j
  rcases cases with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have h (u : Fin 3) (e : u ≠ 2) : law R first u 1 := by
      rw [face_iff]
      simp [first, f_ne_g.symm, input, e, add_comm]
    exact choose first first_subset_both 1 (h i hi) (h j hj)
  · have h (u : Fin 3) (e : u ≠ 0) : law R second u 1 := by
      rw [face_iff]
      have hu : u = 1 ∨ u = 2 := (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) u e
      rcases hu with rfl | rfl <;> simp [second, f_ne_g, input]
    exact choose second (by decide) 1 (h i hi) (h j hj)
  · have h (u : Fin 3) (e : u ≠ 1) : law R both u 0 := by
      rw [face_iff]
      simp [both, input, e]
    exact choose both (by decide) 0 (h i hi) (h j hj)

/-- Neither the failure symbol nor any single concrete pair works at all
three inputs, even though each pair has a common repair. -/
theorem no_common [Nontrivial R] : ¬ ∃ z, ∀ i, valid (law R) both i z := by
  rintro ⟨_ | ⟨K,a⟩, h⟩
  · obtain ⟨r, hr, _⟩ := pair R 0 0
    exact valid_none.mp (h 0) (solv_iff_some.mpr ⟨r, hr⟩)
  · have hh (i) := (face_iff R K i a).mp (valid_some.mp (h i)).2
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    by_cases hf : f ∈ K <;> by_cases hg : g ∈ K <;> simp [input, hf, hg] at h0 h1 h2
    · simp [h0] at h1
    · simp [h0] at h2
    · simp [← h0] at h1

end SHIGURE.Ariadne.Overwrite.ThreeRows
