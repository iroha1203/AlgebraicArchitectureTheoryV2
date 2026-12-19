import Formal.SHIGURE.Part5.Transport.ProtocolBaseLoop
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyProtocol

/-!
# 構成14.10b　局所定数な二点の複製と辺の忘却

## Implementation notes

二点の交換と定数写像を第4章の定数層で実現する。
整数のスペクトルの点で二つの合成が異なることを確かめる。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy


namespace Failure
open SHIGURE.Transport.Execution.Swap

/-- 整数係数に固定する。 -/
abbrev base := Spec (CommRingCat.of ℤ)

/-- 二点を複製した層。 -/
abbrev pair := constantCarrier base Bool

/-- 各点で交換する。 -/
def flip : pair ⟶ pair := constantCarrierMap base Bool.not

/-- どの点でも偽を返す。 -/
def collapse : pair ⟶ pair := constantCarrierMap base (fun _ => false)

/-- 交換の後に定数観測をしても同じ。 -/
theorem observed : flip ≫ collapse = collapse := rfl

/-- 定数観測の冪等性。 -/
theorem twice : collapse ≫ collapse = collapse := rfl

/-- 逆順では真を返すので、零素イデアルでも差が出る。 -/
theorem different : flip ≫ collapse ≠ collapse ≫ flip := by
  let u := Over.mk (𝟙 base)
  let p : base := (⟨⊥,inferInstance⟩ : PrimeSpectrum ℤ)
  let x : LocallyConstant base Bool := LocallyConstant.const _ false
  intro h
  exact Bool.false_ne_true (congrArg (fun f : pair ⟶ pair =>
    (show LocallyConstant base Bool from f.val.app (op u) x) p) h)

/-- 定数切断に印を付けた生記録で許容条件の反映が破れる。 -/
theorem loses :
    let u := Over.mk (𝟙 base)
    let x := Loop.record flip collapse collapse (sections u) (LocallyConstant.const base false) observed
    ¬ x.Valid ∧ (x.keep inclusion).Valid :=
  Loop.loses flip collapse collapse (sections (Over.mk (𝟙 base))) (LocallyConstant.const base false)
    observed twice different

/-- 複製方式の制限関手は充満でない。 -/
theorem not_full : ¬ (select inclusion (Loop.obs pair)).Full :=
  Loop.not_full flip collapse collapse observed twice different

end Failure

end SHIGURE.Transport.Execution.Marked.Change.Copy
