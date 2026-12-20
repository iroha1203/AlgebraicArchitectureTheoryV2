import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Image

/-!
# 20.6 節　比較行列の階数検査

## Implementation notes

補題19.6 の消去で得た階数が列数と行数に同時に等しいかを調べる。
未使用の列があれば二つの異なる核の元、未使用の行があれば像に入らない
代表が計算できる。空行列も同じ検査に含める。
-/

namespace SHIGURE.LawSupport.FaceTest

open Smith Matrix

variable {k : Type*} [Field k] [DecidableEq k] {m n : ℕ} {A : Mat k m n}
  (f : Form (fieldStrategy k).toArithmetic A)

/-- 任意の体上で消去された行列の単射性を列数とピボット数で判定する。 -/
theorem injective_iff_rank :
    Function.Injective A.mulVec ↔ f.diag.rank = n := by
  constructor
  · intro h
    have hx (t) : A *ᵥ (f.kernelMatrix *ᵥ t) = 0 :=
      (f.kernelMatrix_iff _).mpr ⟨t, rfl⟩
    have he := f.kernelMatrix_injective (h ((hx 0).trans (hx (fun _ => 1)).symm))
    by_contra hn
    have hle := f.diag.cols
    exact zero_ne_one (congrFun he ⟨0, by omega⟩)
  · intro h x y hxy
    have he : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    obtain ⟨t, ht⟩ := (f.kernelMatrix_iff _).mp he
    have ht' : t = 0 := by
      funext i
      exact (show False by have hi := i.isLt; omega).elim
    rw [ht', Matrix.mulVec_zero] at ht
    exact sub_eq_zero.mp ht.symm

/-- 任意の体上で消去された行列の全射性を行数とピボット数で判定する。 -/
theorem surjective_iff_rank :
    Function.Surjective A.mulVec ↔ f.diag.rank = m := by
  constructor
  · intro h
    let z : Fin (m - f.diag.rank) → k := fun _ => 1
    have he := (residual_zero f _).mpr (h (liftResidual f z))
    rw [residual_lift] at he
    by_contra hn
    have hle := f.diag.rows
    exact one_ne_zero (congrFun he ⟨0, by omega⟩)
  · intro h y
    apply (residual_zero f y).mp
    funext i
    exact (show False by have hi := i.isLt; omega).elim

/-- 20.6 節。計算した比較行列に対する階数判定。 -/
def testRank (A : Mat k m n) : Decidable (Function.Bijective A.mulVec) :=
  decidable_of_iff _
    (and_congr (injective_iff_rank (fieldForm A)) (surjective_iff_rank (fieldForm A))).symm

end SHIGURE.LawSupport.FaceTest
