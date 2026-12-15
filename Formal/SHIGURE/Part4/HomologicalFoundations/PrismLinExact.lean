import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinSection
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinSweep

/-! # Exactness after linearization of a face retraction (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open Finset
universe u
variable (R : Type u) [CommRing R] {X : ℕ → Type u} {Y : Type u}
  (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

/-- Exactness at vertices uses the augmentation kernel, without any
positive-degree cycle condition. -/
theorem exact_vertex (r : Retraction d a) :
    Function.Exact (boundary R d 0) (push R (a 0)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := path_primitive R d r.path 0 x (by intros; omega)
    refine ⟨y, ?_⟩
    rw [hy]
    rw [push_id, ← push_push, hx, map_zero, sub_zero]
  · rintro ⟨y, rfl⟩
    exact push_aug_boundary_zero R d r y

/-- The projection to the constant labels and the difference from that
projection both have primitives. Their sum fills any positive cycle. -/
theorem fill_cycle (r : Retraction d a) (n : ℕ) (x : X (n+1) →₀ R)
    (hx : boundary R d n x = 0) :
    ∃ y, boundary R d (n+1) y = x := by
  obtain ⟨y, hy⟩ := path_primitive R d r.path (n+1) x (by
    rintro m h
    obtain rfl := Nat.succ.inj h
    exact hx)
  obtain ⟨z, hz⟩ := section_boundary R d r n x hx
  refine ⟨y + z, ?_⟩
  rw [map_add, hy, hz, sub_add_cancel]
  exact push_id R x

/-- Exactness in every positive degree as soon as the alternating faces
define a differential. -/
theorem exact_positive (r : Retraction d a) (n : ℕ)
    (sq : ∀ x, boundary R d n (boundary R d (n+1) x) = 0) :
    Function.Exact (boundary R d (n+1)) (boundary R d n) := by
  intro x
  refine ⟨fill_cycle R d r n x, ?_⟩
  rintro ⟨y, rfl⟩
  exact sq y

end SHIGURE.Transitivity.Prism
