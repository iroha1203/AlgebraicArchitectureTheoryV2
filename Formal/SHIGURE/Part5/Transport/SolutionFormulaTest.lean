import Formal.SHIGURE.Part5.Transport.SolutionFormula

/-!
# 設定14.9　値の同一視と演算の可換性

## Implementation notes

二点を観測してから否定する有限式に対し、値を単元集合へ潰す場合と
二点のまま演算だけを変更する場合を比較する。
-/

open CategoryTheory
namespace SHIGURE.Transport.Solution.Binary

/-- 一つの読み取りに一つの演算を施す。 -/
def unary {E : Type} (f : E → E) : Formula (Discrete E) E :=
  .node (A := fun _ : Fin 1 => E) (fun x => f (x 0)) (fun _ => .leaf (𝟭 _))

/-- 二つの読み取り値を一つにする関手。 -/
def collapse : Discrete Bool ⥤ Discrete Unit := Discrete.functor fun _ => .mk ()

/-- 否定と単元の恒等操作は、非単射な値写像と可換。 -/
theorem accepts :
    Formula.Respects collapse (unary Bool.not) (unary id) (fun _ => ()) ∧
    ¬ Function.Injective (fun _ : Bool => ()) := by
  refine ⟨.node (fun _ _ => ()) (fun _ => .leaf (fun _ => rfl)) (fun _ => rfl),?_⟩
  exact fun h => Bool.false_ne_true (h rfl)

/-- 値をそのまま運び、否定だけを取り除く変更は許されない。 -/
theorem rejects :
    ¬ Formula.Respects (𝟭 (Discrete Bool)) (unary Bool.not) (unary id) id := by
  intro h
  exact Bool.false_ne_true (h.eval_map (.mk false))

end SHIGURE.Transport.Solution.Binary
