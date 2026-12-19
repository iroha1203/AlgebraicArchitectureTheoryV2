import Formal.SHIGURE.Part5.Arithmetic.ScopedDegree
import Mathlib.LinearAlgebra.StdBasis

/-!
# 構成16.28　固定座標の除去

## Implementation notes

固定成分で消える部分群と残る成分の直積を零延長で対応させる。補集合上の座標が整数基底の添字として残るので、単に有限自由性を取り出す場合と違い各基底ベクトルを追跡できる。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion


open Piece

variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)] (U : Set I)

/-- 構成16.28 の固定成分を除く座標同型。固定成分は制限写像の核で消える。 -/
def remove : (cut A U).ker ≃+ Values A Uᶜ where
  toFun d := cut A Uᶜ d.val
  invFun d := ⟨extend A Uᶜ d, by
    change cut A U _ = 0
    funext i
    exact extend_out A d (not_not.mpr i.property)⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ Uᶜ
    · exact extend_mem A _ h
    · exact (extend_out A _ h).trans (congrFun
        (show cut A U d.val = 0 from d.property) ⟨i,not_not.mp h⟩).symm
  right_inv := cut_extend A
  map_add' d e := map_add (cut A Uᶜ) d.val e.val

/-- 構成16.28 の残る座標は元の成分と一致する。 -/
theorem remove_apply (d : (cut A U).ker) (i : ↥(Uᶜ : Set I)) :
    remove A U d i = d.val i.val := rfl

/-- 構成16.28 の整数基底の直積。添字は本文の非固定セルとその終点の基底の組。 -/
def remainingBasis [Finite I] (r : I → ℕ)
    (b : ∀ i, Basis (Fin (r i)) ℤ (A i)) :
    Basis (Σ i : ↥(Uᶜ : Set I), Fin (r i.val)) ℤ (cut A U).ker := by
  classical
  letI := Fintype.ofFinite ↥(Uᶜ : Set I)
  exact (Pi.basis fun i : ↥(Uᶜ : Set I) => b i.val).map (remove A U).symm.toIntLinearEquiv

end SHIGURE.Ariadne.Integral
