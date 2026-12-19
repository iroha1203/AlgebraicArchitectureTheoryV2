import Formal.SHIGURE.Part5.Operations.PrimitiveRead

/-!
# 構成16.12　実際の状態で区別できる移動

## Implementation notes

整数和は局所状態への加算として作用する。一回の作用から任意の有限台の整数和へ移る。
-/

open Finsupp
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop)

/-- 構成16.12 の局所状態を原始操作の整数和で更新する。 -/
def act (x : Moves R) (n : L × S →₀ ℤ) : Moves R := x + (differences R).mkQ n

/-- 構成16.12 の一回の作用は原始操作の剰余類の加算。 -/
theorem act_single (x : Moves R) (p : L × S) : act R x (single p 1) = x + step R p := rfl

end SHIGURE.Diagnostic.Operation
