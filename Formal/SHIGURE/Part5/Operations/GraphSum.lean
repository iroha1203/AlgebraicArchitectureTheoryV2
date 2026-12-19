import Formal.SHIGURE.Part5.Operations.GraphForest
import Mathlib.Algebra.Group.Basic

/-!
# 定理16.13　道に沿う向き付きの和

## Implementation notes

辺値は構成16.12 の向き付き評価を使う。グラフと係数は一般のままとし、可視辺での有理数の和と全域木での整数和に同じ定義を使う。
-/

open SimpleGraph
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {V : Type u} {G : SimpleGraph V} {A : Type v} [AddCommGroup A] (w : V → V → A)

/-- 定理16.13 の向き付きの道和。 -/
def walkSum {x y : V} : G.Walk x y → A
  | .nil => 0
  | .cons (u := a) (v := b) _ p => w a b + walkSum p

variable {x y z : V}

/-- 定理16.13 の空和。 -/
theorem walkSum_nil (x : V) : walkSum w (G := G) (.nil (u := x)) = 0 := rfl

/-- 定理16.13 の先頭の一辺を分ける。 -/
theorem walkSum_cons (h : G.Adj x y) (p : G.Walk y z) :
    walkSum w (.cons h p) = w x y + walkSum w p := rfl

/-- 定理16.13 の末尾の一辺を分ける。 -/
theorem walkSum_concat (p : G.Walk x y) (h : G.Adj y z) :
    walkSum w (p.concat h) = walkSum w p + w y z := by
  induction p with
  | nil => simp [Walk.concat_nil,walkSum]
  | cons h' p ih => rw [Walk.concat_cons,walkSum_cons,walkSum_cons,ih,add_assoc]

end SHIGURE.Diagnostic.Operation
