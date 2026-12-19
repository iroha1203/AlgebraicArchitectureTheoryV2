import Formal.SHIGURE.Part5.Transport.ContextTyped
import Formal.SHIGURE.Part5.Transport.SolutionRuleTest

/-!
# 設定14.9(4)　二点の型とパラメータ

## Implementation notes

第8章の零項規則と二成分の証人に対し、ビットの反転を二回行う経路を
恒等経路と比較する。片方だけを変更するとパラメータの可換性が失われる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Solution.BitRules

/-- 二回反転すれば全型とパラメータで元に戻る。 -/
theorem twice : Typed (onBits Bool.not) (onBits Bool.not) (onBits id) (onBits id) where
  data _ x := Discrete.ext (Bool.not_not (show Discrete Bool from x).as)
  parameter _ p := Bool.not_not p

/-- パラメータの変更が片側だけで行われる場合。 -/
theorem once : ¬ Typed (onBits Bool.not) (onBits id) (onBits id) (onBits id) :=
  fun h => Bool.false_ne_true (h.parameter () true)

/-- 同じ二つの証人を読み出した記録で二経路の一致を確認。 -/
theorem twice_witness (x : data.Data shape.outputType) :
    let W : Witness shape := .pair (.atom ()) (.atom ())
    W.map (onBits Bool.not) (W.map (onBits Bool.not) ((rules id).witness x)) =
      W.map (onBits id) (W.map (onBits id) ((rules id).witness x)) :=
  twice.witnesses _ _

end SHIGURE.Transport.Solution.BitRules
