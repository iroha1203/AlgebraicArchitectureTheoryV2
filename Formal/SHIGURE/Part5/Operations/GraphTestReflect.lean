import Formal.SHIGURE.Part5.Operations.GraphReflect
import Formal.SHIGURE.Part5.Operations.ReadTest

/-!
# 例16.14　全辺が見える三角形での反映

## Implementation notes

定理16.13 を一つの原始操作と全支持の三角形に適用する。周期 1 の診断は補正不能であり、零遷移には全域木による補正を使える。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

/-- 例16.14 の全支持の三角形では、任意の非橋辺にそのラベルの可視辺がある。 -/
theorem visible : ∀ f : cells.E, ¬ (graph cells).IsBridge (ends cells f) →
    ∀ a : Label data.value, ∃ i : (input.visible a).E, i.val = f :=
  fun f _ a => ⟨edge a f,rfl⟩

/-- 例16.14 の第一の遷移を消す補正は存在しない。 -/
theorem not_correctable :
    ¬ ∃ n, diff cells noneRelated n = mismatch cells noneRelated pulse 0 := by
  intro h
  have hv := reflection input preserves complete triangle_simple visible pulse 0
  exact diag_pulse (hv.1.mpr (hv.2.mpr h))

/-- 例16.14 の同じ入力で、零遷移なら任意の状態で定理16.13 の補正を使える。 -/
theorem correct_zero (p : cells.V → Moves noneRelated) :
    diff cells noneRelated (correction input preserves complete (mismatch cells noneRelated 0 p)) =
      mismatch cells noneRelated 0 p :=
  diff_correction input preserves complete triangle_simple visible 0 p (diag_zero p)

end Circuit

end SHIGURE.Diagnostic.Operation
