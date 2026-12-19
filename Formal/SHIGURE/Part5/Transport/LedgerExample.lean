import Formal.SHIGURE.Part5.Transport.LedgerComparison

/-!
# 例14.8　空語への翻訳が必要な場合

## Implementation notes

同じ分割台帳の同じ状態写像で、compact を残す場合と空語にする場合を比較する。
係数の例には整数から有理数への標準の環射を用いる。
-/

open SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
namespace SHIGURE.Transport.Account.Test

/-- 文字を変更しないまま内部表示だけを変える候補。 -/
def unchanged : StateMap (WordTranslation.identity (SplitSort ℤ))
    (split ℤ 1 (-1)) (split ℤ 1 (-1)) where
  mapState _ := collect

/-- 一単位を振り替えるだけで、内部表示の変更との非可換性が見える。 -/
theorem fails :
    collect (transfer ((0,0) : ℤ × ℤ) 1) ≠ transfer (collect (0,0)) 1 := by decide

/-- 同じ状態写像が空語への翻訳なら保存し、恒等翻訳なら保存しない。 -/
theorem translation_matters :
    ForwardSimulation (collectMap ℤ) ∧ ¬ ForwardSimulation unchanged := by
  refine ⟨collect_forward ℤ,fun h => ?_⟩
  obtain ⟨_,e⟩ := h (s := .state) (t := .state) (.compact 1) (0,0) True.intro
  exact fails e

/-- 整数から有理数へ係数を変えた後も同じ公開量が得られる。 -/
theorem rational :
    (square (Int.castRingHom ℚ)).left ((change ℤ).left (2,3)) = ((5,0) : ℚ × ℚ) ∧
      (square (Int.castRingHom ℚ)).right ((projection ℤ).left (2,3)) = (5 : ℚ) := by
  change (((5 : ℤ) : ℚ),((0 : ℤ) : ℚ)) = (5,0) ∧ ((5 : ℤ) : ℚ) = 5
  decide

end SHIGURE.Transport.Account.Test
