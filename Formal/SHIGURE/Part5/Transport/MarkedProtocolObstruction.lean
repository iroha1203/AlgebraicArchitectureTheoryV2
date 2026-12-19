import Formal.SHIGURE.Part5.Transport.MarkedProtocolSwap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolInvariant

/-!
# 構成14.10b　交換の固定点による持ち上げの障害

## Implementation notes

終域を交換 protocol に固定する。許容記録の像が辺を忘れた定数記録と
比較可能なら、終域の同型を消すことで元の状態写像も定数となる。
印があるため始域は空にならず、交換の固定点が生じてしまう。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Swap
open SHIGURE.Transport.Execution.Swap

variable (x : Step observation (𝟭 (Type)))

/-- 制限後の定数記録への比較により、元の状態写像は任意の二点で一致する。 -/
theorem equal_values (f : x.keep inclusion ⟶ collapse.keep inclusion)
    (a b : x.src.left.obj ((paths inclusion).obj vertex)) :
    x.h _ a = x.h _ b := by
  let t := Step.Comparison.atVertex f.right vertex
  apply t.toEquiv.injective
  exact (congrFun (f.square vertex) a).trans (congrFun (f.square vertex) b).symm

/-- 交換を終域に持つ元の許容記録からは、定数記録に比較できない。 -/
theorem no_lift (h : x.Valid) (α : x.dst.model h.dst ≅ protocol)
    (f : x.keep inclusion ⟶ collapse.keep inclusion) : False := by
  let v := (paths inclusion).obj vertex
  let a : x.src.left.obj v := x.mark v
  let g := x.arrow h ≫ α.hom
  have eq : g.left.app v (x.src.left.map loop a) = g.left.app v a :=
    congrArg (α.hom.left.app v) (equal_values x f _ _)
  have bad : g.left.app v a = !g.left.app v a :=
    eq.symm.trans (congrFun (g.left.naturality loop) a)
  generalize g.left.app v a = b at bad
  cases b <;> contradiction

end SHIGURE.Transport.Execution.Marked.Swap
