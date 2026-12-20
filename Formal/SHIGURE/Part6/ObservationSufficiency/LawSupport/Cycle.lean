import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-!
# 定理20.14　幅を超える巡回群と二つの reading

## Implementation notes

幅 k を最初から添字に使う。閉路の長さの半分は max(2, k+1) であり、
k = 0 でも二つの隣接点は異なる。頂点と辺の計算は巡回群で行い、
値の自然数代表は後の累積和の構成に使う。
-/

namespace SHIGURE.LawSupport.Cycle

/-- 定理20.14 の巡回群の位数。 -/
def size (k : ℕ) : ℕ := max 2 (k + 1)

/-- 定理20.14 では k = 0 の場合にも位数は二以上。 -/
theorem two_le (k : ℕ) : 2 ≤ size k := le_max_left _ _

/-- 指定した幅より巡回群の位数が大きい。 -/
theorem lt_size (k : ℕ) : k < size k := Nat.lt_of_succ_le (le_max_right 2 (k + 1))

/-- 定理20.14 の巡回群の位数が正であること。 -/
instance (k : ℕ) : NeZero (size k) := ⟨(lt_of_le_of_lt (Nat.zero_le k) (lt_size k)).ne'⟩

/-- 巡回群は自明でない。 -/
instance (k : ℕ) : Fact (1 < size k) := ⟨two_le k⟩

/-- 定理20.14 の共通の粗い値 C。 -/
abbrev C (k : ℕ) := ZMod (size k)

/-- 定理20.14 の共通の Source と細かい値。 -/
abbrev Source (k : ℕ) := C k × Bool

/-- 定理20.14 の粗い reading は第一射影。 -/
def read (k : ℕ) : Source k → C k := Prod.fst

/-- 粗い値は共通の Source において実現される。 -/
theorem read_surj (k : ℕ) : Function.Surjective (read k) := fun i => ⟨(i, false), rfl⟩

/-- 定理20.14 の全支持の大きさ。 -/
theorem card (k : ℕ) : Nat.card (C k) = size k := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- 幅 k で観測される集合では少なくとも一点が欠ける。 -/
theorem missing {k : ℕ} {A : Set (C k)} (h : A.ncard ≤ k) : ∃ i, i ∉ A := by
  apply not_forall.mp
  intro hc
  rw [Set.eq_univ_of_forall hc, Set.ncard_univ, card] at h
  exact (lt_size k).not_ge h

/-- 巡回群の隣り合う二点は異なる。 -/
theorem next_ne {k : ℕ} (i : C k) : i + 1 ≠ i := by
  exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero i).symm))

/-- 例20.15 で使う二つの交差頂点の添字は異なる。 -/
theorem pred_ne (k : ℕ) : (-1 : C k) ≠ 0 := neg_ne_zero.mpr one_ne_zero

/-- 幅零では巡回群の位数を二に取る。 -/
theorem size_zero : size 0 = 2 := rfl

end SHIGURE.LawSupport.Cycle
