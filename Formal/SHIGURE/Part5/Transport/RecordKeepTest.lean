import Formal.SHIGURE.Part5.Transport.RecordFixed
import Formal.SHIGURE.Part5.Transport.RecordSquare

/-!
# 系14.5a　写像の証人を残す忘却の検査

## Implementation notes

恒等制限は二乗写像とその負へ向かう二本の比較をともに残せる。
零線形写像の終域で証人を定数 1 に取り替える規則は保存条件に反する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 恒等制限で担体写像をそのまま残す。 -/
def keepFunction : Record.Keep endomaps (𝟭 (Discrete Unit)) endomaps where
  app _ x := x
  preserves h := h

/-- 比較を残すためには零写像の終域に付ける関数も 0 を保つ必要がある。 -/
theorem no_constant :
    ¬ ∃ ρ : Record.Keep endomaps (𝟭 (Discrete Unit)) endomaps,
      ρ.app (destination 0).fst (fun x : ℤ => x ^ 2) = (fun _ : ℤ => (1 : ℤ)) := by
  rintro ⟨ρ,h⟩
  have hz : endomaps.keeps zeroRecord.val squareSource.snd (fun x : ℤ => x ^ 2) := by
    intro x
    exact (show (0 : ℤ) = 0 ^ 2 by norm_num)
  have t := ρ.preserves hz
  rw [h] at t
  exact Int.one_ne_zero (t (0 : ℤ)).symm

end SHIGURE.Transport.Exact.Integer
