import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRow

/-!
# 命題16.10　有限 Mayer–Vietoris 複体の交代符号

## Implementation notes

有限交差の添字に全順序を選び、`alt` の右から数える規約を使う。最大元の挿入で
既存の項は一斉に符号が変わるため、二重和の添字を入れ替えずに帰納できる。
各段の関数を任意に取ることで、セルの座標を零延長した関数にも適用できる。
-/

open Finset

namespace SHIGURE.Diagnostic.Confluence

variable {ι Λ : Type*} [LinearOrder ι] [CommRing Λ]

/-- 命題16.10 の交代和 `alt` の補題。定義16.1 の係数環上で最大元を除く項を
取り出す。最大性 `ha` は `Finset.induction_on_max` の帰納段階で得られる。 -/
theorem alt_insert_max (f : Finset ι → Λ) (a : ι) (S : Finset ι) (ha : ∀ i ∈ S, i < a) :
    alt f (insert a S) = f S - alt (fun T => f (insert a T)) S := by
  have h : a ∉ S := fun ha' => (ha a ha').ne rfl
  have htop : (insert a S).filter (a < ·) = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact lt_irrefl _
    · exact (ha i hi).not_gt
  rw [alt_eq_sum, sum_insert h, htop, card_empty, pow_zero, one_mul, erase_insert h,
    sub_eq_add_neg, alt_eq_sum, ← sum_neg_distrib]
  refine congrArg (f S + ·) (sum_congr rfl ?_)
  intro i hi
  have hmem : a ∉ S.filter (i < ·) := fun hm => h (mem_filter.mp hm).1
  rw [filter_insert, if_pos (ha i hi), card_insert_of_notMem hmem, pow_succ,
    erase_insert_of_ne (ha i hi).ne', mul_neg_one, neg_mul]

/-- 命題16.10 の有限交差の交代和 `alt` を二度取ると零になる。
定義16.1 の任意の係数環と交差の添字の任意の全順序で成立する。 -/
theorem alt_alt (f : Finset ι → Λ) (S : Finset ι) : alt (alt f) S = 0 := by
  induction S using Finset.induction_on_max generalizing f with
  | h0 => exact alt_empty _
  | step a S ha ih =>
    have e : alt (fun T => alt f (insert a T)) S =
        alt f S - alt (alt (fun T => f (insert a T))) S := by
      simp only [alt_eq_sum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro i _
      rw [← mul_sub]
      exact congrArg (_ * ·) (alt_insert_max f a (S.erase i)
        (fun j hj => ha j (mem_of_mem_erase hj)))
    rw [alt_insert_max (alt f) a S ha, e, ih, sub_zero, sub_self]

end SHIGURE.Diagnostic.Confluence
