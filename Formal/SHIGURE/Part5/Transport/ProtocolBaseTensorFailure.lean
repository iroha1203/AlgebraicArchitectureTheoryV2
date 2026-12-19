import Formal.SHIGURE.Part5.Transport.ProtocolBaseLoop
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensor

/-!
# 構成14.10b　整数の二成分における非可逆性

## Implementation notes

二成分の交換のループと第一成分への射影を用いる。
観測を零とした線形写像の図式で、辺を忘れた側だけに許容記録を与える。
-/

open CategoryTheory
open scoped TensorProduct
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution


namespace Failure
open SHIGURE.Transport.Execution.Swap

/-- 整数二成分の加群。 -/
abbrev pair := ModuleCat.of ℤ (ℤ × ℤ)

/-- ループの交換作用。 -/
def flip : pair ⟶ pair := ModuleCat.ofHom (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap

/-- 第一成分を残し、第二成分を零にする。 -/
def projection : pair ⟶ pair := ModuleCat.ofHom ((LinearMap.fst ℤ ℤ ℤ).prod 0)

/-- 二つの線形写像の合成を (1,0) の第二成分で区別する。 -/
theorem different : flip ≫ projection ≠ projection ≫ flip := by
  intro h
  exact zero_ne_one (α := ℤ) (congrArg (fun f : pair ⟶ pair => (f (1,0)).2) h)

/-- 交換ループを忘れると射影の記録が許容される。 -/
theorem loses :
    let x := Loop.record flip 0 projection (points ℤ) (1,0) (by simp)
    ¬ x.Valid ∧ (x.keep inclusion).Valid :=
  Loop.loses flip 0 projection (points ℤ) (1,0) (by simp) (by simp) different

/-- 加群の観測付き図式でも辺を忘れる制限は充満でない。 -/
theorem not_full : ¬ (select inclusion (Loop.obs pair)).Full :=
  Loop.not_full flip 0 projection (by simp) (by simp) different

end Failure

end SHIGURE.Transport.Execution.Marked.Change.Tensor
