import Formal.SHIGURE.Part5.Operations.CircuitInteger

/-!
# 例16.14　三辺の閉路和が消える場合の実際の補正

## Implementation notes

整数座標と実際の係数群の同型を逆にたどり、遷移と状態をともに与える。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

/-- 例16.14 の第二の遷移 (1,1,−2)。 -/
def balanced (e : cells.E) : Moves noneRelated := integer.symm (![1,1,-2] e)

/-- 例16.14 の頂点補正 (0,1,2)。 -/
def fixState (v : cells.V) : Moves noneRelated := integer.symm (![0,1,2] v)

/-- 例16.14 の第二の遷移の読取値。 -/
theorem integer_balanced (e : Fin 3) : integer (balanced e) = ![1,1,-2] e :=
  integer.apply_symm_apply _

/-- 例16.14 の補正の読取値。 -/
theorem integer_fixState (v : Fin 3) : integer (fixState v) = ![0,1,2] v :=
  integer.apply_symm_apply _

/-- 例16.14 の第二の遷移の閉路和は零。 -/
theorem total_balanced : total (mismatch cells noneRelated balanced 0) = 0 := by
  rw [mismatch_zero,total_apply,integer_balanced,integer_balanced,integer_balanced]
  decide

/-- 例16.14 での補正の微分は実際の第二の遷移に一致する。 -/
theorem fixState_diff :
    diff cells noneRelated fixState = mismatch cells noneRelated balanced 0 := by
  rw [mismatch_zero]
  funext e
  apply integer.injective
  rw [diff_apply,map_sub]
  change Fin 3 at e
  change integer (fixState (e+1)) - integer (fixState e) = integer (balanced e)
  rw [integer_fixState,integer_fixState,integer_balanced]
  fin_cases e <;> decide

/-- 例16.14 の補正後には三辺すべての実際の不一致が零。 -/
theorem fixed :
    mismatch cells noneRelated balanced fixState = 0 := by
  have eq := (repair_read input preserves ℚ balanced 0 fixState fixState_diff).2.1
  rwa [zero_add] at eq

/-- 例16.14 の第二の遷移は実際の障害と診断類の両方が消える。 -/
theorem both_zero :
    obstruction cells noneRelated balanced 0 = 0 ∧ diag input preserves ℚ triangle_simple balanced 0 = 0 := by
  have hv := reflection input preserves complete triangle_simple visible balanced 0
  have ho := hv.2.mpr ⟨_,fixState_diff⟩
  exact ⟨ho,hv.1.mpr ho⟩

end Circuit

end SHIGURE.Diagnostic.Operation
