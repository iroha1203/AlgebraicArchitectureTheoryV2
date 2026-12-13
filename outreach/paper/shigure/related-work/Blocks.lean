import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! Rectangular tests. A digit contributes the same multiple of a column in every row. -/
namespace ArchSigPaper.Blocks
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def total (a : J → I → ℕ) (j : J) := ∑ i, a j i

def run (a : J → I → ℕ) {b : ℕ} (x : I → Fin b) (j : J) :=
  ∑ i, a j i * (x i).val

def box (a : J → I → ℕ) {b : ℕ} (x : I → Fin b) (j : J) :
    Fin (total a j * (b-1) + 1) :=
  ⟨run a x j, by
    apply Nat.lt_succ_of_le
    unfold total run
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (x i).isLt)⟩

theorem capacity (a : J → I → ℕ) {b : ℕ} (h : Function.Injective (run a (b := b))) :
    b ^ Fintype.card I ≤ ∏ j, (total a j * (b-1) + 1) := by
  classical
  have inj : Function.Injective (box a (b := b)) :=
    fun _ _ e => h (funext fun j => congrArg Fin.val (congrFun e j))
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective _ inj

theorem seven (a : I → ℕ)
    (h : Function.Injective fun x : I → Fin 7 => ∑ i, a i * (x i).val) :
    7 ^ Fintype.card I ≤ (∑ i, a i) * 6 + 1 := by
  have inj : Function.Injective (run (fun _ : Unit => a) (b := 7)) :=
    fun _ _ e => h (congrFun e ())
  simpa [total] using capacity _ inj

/-- If a single input digit is used in two rows, split its column into the
first row and the rest. Full coverage would realize the two pieces using
disjoint digits, contradicting uniqueness. -/
theorem exclusive (a : J → I → ℕ) (h : Function.Injective (run a (b := 3)))
    (eq : 3 ^ Fintype.card I = ∏ j, (total a j * 2 + 1)) (i : I) :
    ∃! j, 0 < a j i := by
  classical
  have inj : Function.Injective (box a (b := 3)) :=
    fun _ _ e => h (funext fun j => congrArg Fin.val (congrFun e j))
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simpa [Fintype.card_pi] using eq⟩).2
  let e : I → Fin 3 := fun k => if k = i then 1 else 0
  have single (j) : run a e j = a j i := by simp [run, e, apply_ite]
  have nz : ∃ j, 0 < a j i := by
    by_contra! hn
    have he := h (a₁ := e) (a₂ := fun _ => 0) (funext fun j => by
      rw [single]; simp [run, Nat.eq_zero_of_le_zero (hn j)])
    simpa [e] using congrFun he i
  obtain ⟨j,hj⟩ := nz
  refine ⟨j,hj,?_⟩
  intro l hl
  by_contra ne
  obtain ⟨x,hx⟩ := onto fun k => if k = j then box a e k else 0
  obtain ⟨y,hy⟩ := onto fun k => if k = j then 0 else box a e k
  have xx (k) : run a x k = if k = j then a k i else 0 := by
    have := congrArg Fin.val (congrFun hx k)
    split <;> rename_i hk <;> simpa [hk, box, single] using this
  have yy (k) : run a y k = if k = j then 0 else a k i := by
    have := congrArg Fin.val (congrFun hy k)
    split <;> rename_i hk <;> simpa [hk, box, single] using this
  have term (k t) (w : I → Fin 3) : a k t * (w t).val ≤ run a w k :=
    single_le_sum (f := fun u => a k u * (w u).val) (fun _ _ => Nat.zero_le _) (mem_univ t)
  let z : I → Fin 3 := fun t => if x t = 0 then y t else x t
  have hz (k) : run a z k = run a x k + run a y k := by
    unfold run
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : x t = 0
    · simp [z, ht]
    by_cases hk : k = j
    · have hy0 := term k t y
      rw [yy, if_pos hk] at hy0
      simp [z, ht, Nat.eq_zero_of_le_zero hy0]
    · have hx0 := term k t x
      rw [xx, if_neg hk] at hx0
      have ha := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hx0)).resolve_right
        (fun hzero => ht (Fin.ext hzero))
      simp [ha]
  have he : z = e := h (funext fun k => by rw [hz, xx, yy, single]; split <;> simp)
  have hx0 := term l i x
  have hy0 := term j i y
  rw [xx, if_neg ne] at hx0
  rw [yy, if_pos rfl] at hy0
  have xi := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hx0)).resolve_left hl.ne'
  have yi := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hy0)).resolve_left hj.ne'
  simpa [z, e, show x i = 0 from Fin.ext xi, show y i = 0 from Fin.ext yi] using congrFun he i

theorem shared_three : Function.Injective
    (fun x : Fin 3 → Fin 3 => ((x 0).val + 2 * (x 1).val, (x 1).val + 2 * (x 2).val)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  funext i
  apply Fin.ext
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> omega

#print axioms capacity
#print axioms seven
#print axioms exclusive
#print axioms shared_three
end ArchSigPaper.Blocks
