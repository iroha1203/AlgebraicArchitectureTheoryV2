import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Interval.Finset.Fin

/-!
# 例16.11・補題D.2　可視な閉路辺からの頂点値の復元

## Implementation notes

辺の値は閉路の進行方向で読む。全辺が見えるときは一周和が零であれば、
番号の小さい辺からの累積和が原始元になる。見えない辺があれば、その一つで
一周和を零に補正して同じ構成を使う。得た頂点関数は可視頂点に制限できる。
この方法では係数環における除算も連結成分の列挙も必要ない。
-/

namespace SHIGURE.Diagnostic.Jump

variable {n : ℕ} [NeZero n] {Λ : Type*} [CommRing Λ]

/-- 例16.11 の三辺と補題D.2 の閉路に共通の相殺。非空な巡回順で全頂点を一度ずつ読む。 -/
private theorem sum_differences (x : Fin n → Λ) :
    ∑ i, (x (i + 1) - x i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x

/-- 補題D.2 の全閉路で、一周和が零ならば累積和の頂点差が各辺の値に戻る。 -/
private theorem integrate (y : Fin n → Λ) (hy : ∑ i, y i = 0) :
    ∃ x : Fin n → Λ, ∀ i, x (i + 1) - x i = y i := by
  let x (i : Fin n) := ∑ j ∈ Finset.Iio i, y j
  have step (i : Fin n) (hi : i.val + 1 < n) : x (i + 1) - x i = y i := by
    unfold x
    rw [Fin.Iio_add_one_eq_Iic hi, ← Finset.Iio_insert, Finset.sum_insert (by simp),
      add_sub_cancel_right]
  refine ⟨x, fun i => ?_⟩
  by_cases hi : i.val + 1 < n
  · exact step i hi
  have h : ∑ j, (x (j + 1) - x j - y j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_differences, hy, sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · exact sub_eq_zero.mp h
  · intro j _ hj
    exact sub_eq_zero.mpr (step j (by omega))

omit [NeZero n] in
/-- 例16.11・補題D.2 の可視辺条件 `p` を満たす辺の値を、一周和が零になるよう延長する。
全辺可視のときだけ一周和の仮定を使う。 -/
private theorem extend_zero_sum (p : Fin n → Prop) (z : {i // p i} → Λ)
    (hz : ∀ h : ∀ i, p i, ∑ i, z ⟨i, h i⟩ = 0) :
    ∃ y : Fin n → Λ, (∑ i, y i) = 0 ∧ ∀ i : {j // p j}, y i.val = z i := by
  classical
  by_cases h : ∀ i, p i
  · exact ⟨fun i => z ⟨i, h i⟩, hz h, fun _ => rfl⟩
  obtain ⟨k, hk⟩ := not_forall.mp h
  let w (i : Fin n) := if hi : p i then z ⟨i, hi⟩ else 0
  refine ⟨fun i => w i - (if i = k then ∑ j, w j else 0), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, sub_eq_zero]
    symm
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · exact if_pos rfl
    · exact fun _ _ h => if_neg h
  · rintro ⟨i, hi⟩
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    simp [w, hi, hik]

/-- 例16.11・補題D.2 の可視な閉路辺に対する原始元の存在判定。
非空な巡回順で、`p` は一つの読み出し値での可視性を表す。定義16.1 の任意の
診断係数環で、辺関数が頂点差から得られる条件は、全辺可視なら一周和が零であること。 -/
theorem exists_primitive_iff (p : Fin n → Prop) (z : {i // p i} → Λ) :
    (∃ x : Fin n → Λ, ∀ i : {j // p j}, x (i.val + 1) - x i.val = z i) ↔
      ∀ h : ∀ i, p i, ∑ i, z ⟨i, h i⟩ = 0 := by
  constructor
  · rintro ⟨x, hx⟩ h
    exact (Finset.sum_congr rfl fun i _ => (hx ⟨i, h i⟩).symm).trans (sum_differences x)
  · intro hz
    obtain ⟨y, hy, he⟩ := extend_zero_sum p z hz
    obtain ⟨x, hx⟩ := integrate y hy
    exact ⟨x, fun i => (hx i.val).trans (he i)⟩

end SHIGURE.Diagnostic.Jump
