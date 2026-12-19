import Formal.SHIGURE.Part5.Diagnostics.LocalCharacter
import Formal.SHIGURE.Part5.Diagnostics.LocalTest
import Formal.SHIGURE.Part5.Diagnostics.QuotTest

/-!
# 定理16.6　一点上の適合空間の非零類

## Implementation notes

例16.7 の三辺に定数 1 を置き、退化部分への制限と適合空間への同型の後でも一周で値 3 を取ることを確認する。
-/

open CategoryTheory CategoryTheory.Limits
open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の定数 1 の制限。細側に面がないため退化部分で閉じる。 -/
def unitClosed : LinearMap.ker (l₂ collapse).dualMap :=
  ⟨ρ₁ collapse (fun _ => 1), LinearMap.ext fun x => by
    have e : x = 0 := Prod.ext (Finsupp.ext fun f => f.val.elim) (Finsupp.ext fun f => f.val.elim)
    rw [e, map_zero, map_zero]⟩

/-- 例16.7 の定数 1 に対応する適合空間の元。 -/
def unitCompatible : R collapse compatible :=
  relationEquiv collapse compatible (classOf (Q collapse compatible) 1 unitClosed)

/-- 例16.7 の一周への評価は 3 である。 -/
theorem unit_circuit :
    pairingW collapse compatible unitCompatible.val
      (θ collapse compatible (vClass collapse compatible circuit)) = 3 := by
  rw [unitCompatible, relationEquiv_class]
  have e : (circuit.val, (0 : LinearMap.range (B collapse))) = arc 0 + arc 1 + arc 2 :=
    Prod.ext rfl (by simp [arc])
  rw [e, map_add, map_add]
  change ρ₁ collapse (fun _ => 1) (arc 0) + ρ₁ collapse (fun _ => 1) (arc 1) +
    ρ₁ collapse (fun _ => 1) (arc 2) = 3
  rw [ρ_arc, ρ_arc, ρ_arc]
  norm_num

/-- 例16.7 の適合空間は非自明。 -/
theorem unit_ne : unitCompatible ≠ 0 := by
  intro h
  have e := unit_circuit
  rw [h, Submodule.coe_zero, map_zero, LinearMap.zero_apply] at e
  norm_num at e

end Point

end SHIGURE.Diagnostic.Image
