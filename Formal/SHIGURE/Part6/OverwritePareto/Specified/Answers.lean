import Formal.SHIGURE.Part6.OverwritePareto.Specified.Kernel
import Formal.SHIGURE.Part6.OverwritePareto.Network.Fiber
import Formal.SHIGURE.Part6.OverwritePareto.Network.Output

/-! # Common physical answers for (21.21)

## Implementation notes

Only the array of written constants is common. The original operations
outside the designation may still depend on the input. Consequently
the physical operations are assembled separately at each input, after
the decoder has chosen the array on the observation image. The failure
branch rules out every physical replacement, even ones presented only
as functions on states.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))

variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

include align in
/-- API for Theorem 21.28. Both tags of a valid reply describe the
original operations, including the projections and all untouched edges. -/
theorem overwrite_valid_physical (v : P) (z : Option (↥K → A)) :
    (D.overwriteSystem K).Valid v z ↔
      match z with
      | none => ¬ ∃ g, D.IsReplacement K v g
      | some a => D.IsReplacement K v (D.overwrite K a v) := by
  cases z with
  | some a =>
    exact (D.overwrite_valid_some K align v a).trans (D.isReplacement_iff K a v).symm
  | none =>
    refine (D.overwrite_valid_none K align v).trans (not_congr ?_)
    exact ⟨fun ⟨a, ha⟩ => ⟨_, (D.isReplacement_iff K a v).mpr ha⟩,
      fun ⟨g, hg⟩ => ⟨_, (D.operationValues K v ⟨g, hg⟩).property⟩⟩

variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
  {I : Type*} [AddCommGroup I] [Module R I] (O : P →ₗ[R] I)

/-- Theorem 21.28 on a single observation fiber. A proposed array is
shared precisely when it works at the representative and its effective
input operator kills every hidden displacement. -/
theorem overwrite_fiber_iff (x : {v : P | v - v₀ ∈ N}) (a : ↥K → A) :
    (∀ y : {v : P | v - v₀ ∈ N}, O x.val = O y.val → D.Laws K a y.val) ↔
      D.Laws K a x.val ∧ N ⊓ O.ker ≤ (D.overwriteB K).ker := by
  constructor
  · intro h
    have hx := h x rfl
    have eq := D.alignment_of_laws K a x.val hx
    refine ⟨hx, fun n hn => ?_⟩
    obtain ⟨hy, e⟩ := shift (translate N v₀) O x hn
    exact (D.laws_add_iff K eq a x.val n hx).mp (h ⟨_, hy⟩ e)
  · rintro ⟨hx, hz⟩ y e
    have eq := D.alignment_of_laws K a x.val hx
    have hy := (D.laws_add_iff K eq a x.val (y.val - x.val) hx).mpr
      (hz (difference_mem (translate N v₀) O y x e.symm))
    rwa [add_sub_cancel] at hy

include sol in
/-- Theorem 21.28. A common physical overwrite on a whole translate
is equivalent to the vanishing of the image of its directions. -/
theorem overwrite_common_iff :
    (∃ a, ∀ x : {v : P | v - v₀ ∈ N}, D.IsReplacement K x.val (D.overwrite K a x.val)) ↔
      N.map (D.overwriteB K) = ⊥ := by
  obtain ⟨x, a, ha⟩ := sol
  have common (b : ↥K → A) := D.overwrite_fiber_iff K N v₀ (0 : P →ₗ[R] P) x b
  simp only [LinearMap.zero_apply, forall_const, LinearMap.ker_zero, inf_top_eq] at common
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  constructor
  · rintro ⟨b, hb⟩
    exact ((common b).mp (fun y => (D.isReplacement_iff K b y.val).mp (hb y))).2
  · intro h
    exact ⟨a, fun y => (D.isReplacement_iff K a y.val).mpr ((common a).mpr ⟨ha, h⟩ y)⟩

variable {J : Type*} {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
  (q : ∀ j, P →ₗ[R] Y j)

include sol in
/-- The literal empty query set in (21.21) suffices exactly when the
specified family of operations has a common array of replacement values. -/
theorem overwrite_empty_iff :
    Selects (observe (ask {v | v - v₀ ∈ N} q) ∅) (fun x => (D.overwriteSystem K).Valid x.val) ↔
      ∃ a, ∀ x : {v : P | v - v₀ ∈ N}, D.IsReplacement K x.val (D.overwrite K a x.val) := by
  have top : (measurement q ∅).ker = ⊤ := by
    apply top_unique
    exact fun n _ => (measurement_zero q ∅ n).mpr fun _ hj => hj.elim
  rw [D.overwrite_selects_iff K N v₀ sol q, top, inf_top_eq,
    D.overwrite_common_iff K N v₀ sol, eq_bot_iff, Submodule.map_le_iff_le_comap]
  exact Iff.rfl

end SHIGURE.Ariadne.Network.Primitives
