import Formal.SHIGURE.Part6.RepairObservation.Linear.Fiber

/-! # Two different tests on hidden input directions

Theorems 21.4 and 21.23. A single solvable input suffices for both lower
bounds. For a fixed observation we need a common reply only on the fiber
of this one input. This stronger form will apply to the questions of
one adaptive run.

## Implementation notes

The actual input set and its translation module are kept separate. The
translate equation is verified below for known linear data and for an
arbitrary coset. Working directly with the intersection of submodules
allows the observation to have any module as codomain. Over the integers
this includes every additive observation into an abelian group.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup I] [Module R I]

/-- Section 21.3. Each input consistent with the known value gives
a translate of the very same kernel. -/
theorem known (L : V →ₗ[R] I) (s : I) (x : {v // L v = s}) (v : V) :
    v ∈ {w | L w = s} ↔ v - x.val ∈ L.ker := by
  rw [Set.mem_setOf_eq, LinearMap.mem_ker, map_sub, x.property, sub_eq_zero]

/-- Section 21.11. A given translate can be centered at any of its points. -/
theorem translate (N : Submodule R V) (v₀ : V) (x : {v // v - v₀ ∈ N}) (v : V) :
    v ∈ {w | w - v₀ ∈ N} ↔ v - x.val ∈ N := by
  constructor
  · intro h
    simpa only [sub_sub_sub_cancel_right] using N.sub_mem h x.property
  · intro h
    simpa only [sub_add_sub_cancel] using N.add_mem h x.property

variable {H Y : Type*} [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y]
  (E : Correction R V H Y) {F : Set V} {N : Submodule R V}
  (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N) (O : V →ₗ[R] I)
  {x : F} (sol : E.Solvable x.val)

include shape in
/-- Observationally equal inputs differ by an element of the hidden module. -/
theorem difference_mem (x y : F) (e : O x.val = O y.val) :
    x.val - y.val ∈ N ⊓ O.ker := by
  refine ⟨(shape y x.val).mp x.property, ?_⟩
  change O (x.val - y.val) = 0
  rw [map_sub, e, sub_self]

include shape in
/-- Conversely every hidden direction can be added to any input. -/
theorem shift (x : F) {n : V} (hn : n ∈ N ⊓ O.ker) :
    x.val + n ∈ F ∧ O x.val = O (x.val + n) := by
  constructor
  · rw [shape x, add_sub_cancel_left]
    exact hn.1
  · rw [map_add, LinearMap.mem_ker.mp hn.2, add_zero]

include shape sol in
/-- Theorem 21.4. The decision lower bound uses a single Boolean reply. -/
theorem decision_lower (z : Bool)
    (ok : ∀ y : F, O x.val = O y.val → E.Decision y.val z) :
    N ⊓ O.ker ≤ E.direction.ker := by
  intro n hn
  obtain ⟨hy, e⟩ := shift shape O x hn
  rw [LinearMap.mem_ker, ← E.obstruction_at sol, ← E.solvable_iff]
  exact (ok ⟨_, hy⟩ e).mp ((ok x rfl).mpr sol)

include shape sol in
/-- Theorem 21.4. The numerical lower bound uses equality of the actual
output vector for the two inputs. -/
theorem numerical_lower (z : Option H)
    (ok : ∀ y : F, O x.val = O y.val → E.Valid y.val z) :
    N ⊓ O.ker ≤ E.B.ker := by
  intro n hn
  obtain ⟨hy, e⟩ := shift shape O x hn
  have h := E.rhs_eq_of_valid sol (ok x rfl) (ok ⟨_, hy⟩ e)
  change E.rhs x.val = E.rhs (x.val + n) at h
  rw [rhs_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include shape in
/-- Sufficiency for decisions follows by factoring the obstruction class. -/
theorem decision_upper (h : N ⊓ O.ker ≤ E.direction.ker) :
    Selects (fun x : F => O x.val) (fun x => E.Decision x.val) := by
  apply (E.decision_iff _ _).mpr
  intro x y e
  have eq : E.obstruction x.val = E.obstruction y.val := sub_eq_zero.mp
    ((E.obstruction_sub _ _).trans (h (difference_mem shape O x y e)))
  exact propext ((E.solvable_iff _).trans ((congrArg (· = 0) eq).to_iff.trans
    (E.solvable_iff _).symm))

include shape in
/-- Sufficiency for numerical outputs factors the right hand side itself. -/
theorem numerical_upper (h : N ⊓ O.ker ≤ E.B.ker) :
    Selects (fun x : F => O x.val) (fun x => E.Valid x.val) := by
  apply (E.numerical_iff _ _).mpr
  intro x y e _
  exact sub_eq_zero.mp ((E.rhs_sub _ _).trans (h (difference_mem shape O x y e)))

include shape sol in
/-- Theorem 21.4, first equivalence in (21.5). -/
theorem decision_kernel :
    Selects (fun x : F => O x.val) (fun x => E.Decision x.val) ↔
      N ⊓ O.ker ≤ E.direction.ker := by
  refine ⟨fun h => ?_, E.decision_upper shape O⟩
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp h x
  exact E.decision_lower shape O sol z hz

include shape sol in
/-- Theorem 21.4, second equivalence in (21.5). -/
theorem numerical_kernel :
    Selects (fun x : F => O x.val) (fun x => E.Valid x.val) ↔
      N ⊓ O.ker ≤ E.B.ker := by
  refine ⟨fun h => ?_, E.numerical_upper shape O⟩
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp h x
  exact E.numerical_lower shape O sol z hz

end SHIGURE.Correction
