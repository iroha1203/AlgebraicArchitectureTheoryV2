import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Countable module towers (Appendix C.4)

Implementation notes. The input consists of adjacent linear maps. Keeping the
modules dependent avoids a common ambient space and makes both the shift and
the equations of Chapter 13 coordinatewise. Longer transitions are computed,
so no coherence or stabilization data are needed to construct the tower.
-/

noncomputable section

namespace SHIGURE.CountableTower

universe u v
variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- C.4, the shift difference used in the two-term complex. -/
def shiftDifference : (∀ n, M n) →ₗ[R] (∀ n, M n) where
  toFun x n := x n - r n (x (n+1))
  map_add' x y := by
    funext n
    simp only [Pi.add_apply, map_add, add_sub_add_comm]
  map_smul' a x := by
    funext n
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- C.4 coordinate formula for the shift difference. -/
@[simp] theorem shiftDifference_apply (x : ∀ n, M n) (n : ℕ) :
    shiftDifference r x n = x n - r n (x (n+1)) := rfl

/-- C.4, the inverse limit as a submodule of the product. -/
abbrev Limit := LinearMap.ker (shiftDifference r)

/-- C.4, the first derived limit in the shift model. -/
abbrev LimOne := (∀ n, M n) ⧸ LinearMap.range (shiftDifference r)

/-- C.4 identifies the kernel with compatible families. -/
theorem mem_limit_iff (x : ∀ n, M n) :
    x ∈ Limit r ↔ ∀ n, x n = r n (x (n+1)) := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [shiftDifference_apply, Pi.zero_apply, sub_eq_zero]

/-- C.4, the shift equation detects the zero obstruction. -/
theorem class_eq_zero_iff (z : ∀ n, M n) :
    (Submodule.Quotient.mk z : LimOne r) = 0 ↔
    ∃ x : ∀ n, M n, ∀ n, x n - r n (x (n+1)) = z n := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun x => funext_iff

/-- C.4, vanishing is equivalent to solvability for all right hand sides. -/
theorem limOne_vanishes_iff :
    Subsingleton (LimOne r) ↔ Function.Surjective (shiftDifference r) :=
  Submodule.Quotient.subsingleton_iff.trans LinearMap.range_eq_top

/-- C.4, lift recursively, starting with the zero element at stage zero. -/
theorem shift_surjective (h : ∀ n, Function.Surjective (r n)) :
    Function.Surjective (shiftDifference r) := by
  intro z
  choose lift hlift using h
  let x : ∀ n, M n := Nat.rec 0 fun n y => lift n (y - z n)
  refine ⟨x, funext fun n => ?_⟩
  change x n - r n (lift n (x n - z n)) = z n
  rw [hlift, sub_sub_cancel]

/-- C.4, transition from stage m back to n. -/
def transition (n : ℕ) {m : ℕ} (h : n ≤ m) : M m →ₗ[R] M n :=
  Nat.leRec (motive := fun m _ => M m →ₗ[R] M n) LinearMap.id
    (fun m _ f => f.comp (r m)) h

/-- C.4, the empty composite is the identity. -/
@[simp] theorem transition_self (n : ℕ) :
    transition r n (le_refl n) = LinearMap.id := by simp [transition]

/-- C.4, extend the composite on the right by one step. -/
theorem transition_succ {n m : ℕ} (h : n ≤ m) :
    transition r n (Nat.le_succ_of_le h) = (transition r n h).comp (r m) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

/-- C.4, factor a transition at an intermediate stage. -/
theorem transition_comp {n m k : ℕ} (h : n ≤ m) (g : m ≤ k) :
    (transition r n h).comp (transition r m g) = transition r n (h.trans g) := by
  induction g with
  | refl => simp
  | @step k g ih =>
    rw [transition_succ r g, ← LinearMap.comp_assoc, ih, transition_succ r (h.trans g)]

/-- C.4, eventual constancy of the image at every stage. -/
def MittagLeffler : Prop :=
  ∀ n, ∃ m, ∃ h : n ≤ m, ∀ k, ∀ g : m ≤ k,
    LinearMap.range (transition r n (h.trans g)) = LinearMap.range (transition r n h)

end SHIGURE.CountableTower
