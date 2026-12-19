import Formal.SHIGURE.Part5.Transport.EndpointClass
import Formal.SHIGURE.Part5.Transport.EndpointThree
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# 定理15.12　非正規な適合部分群による六点の商

## Implementation notes

基点付きの全単射に三点モデルの観測核の表示を合成し、置換の個数を数える。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

namespace Three

/-- 定理15.12 の三点モデルでの剰余類と三点上の置換の全単射。 -/
def permutations :
    (Pair observe (Fin 3) (Fin 3) ⧸ compatible observe (Iso.refl (Fin 3))) ≃ Equiv.Perm (Fin 3) :=
  (classify observe (Iso.refl (Fin 3))).trans kernelEquiv.toEquiv

/-- 定理15.12 の三点モデルで、この全単射は基点を恒等置換へ送る。 -/
theorem permutations_basepoint :
    permutations ↑(1 : Pair observe (Fin 3) (Fin 3)) = 1 := by
  change kernelEquiv (classify observe (Iso.refl (Fin 3)) _) = 1
  rw [classify_basepoint, map_one]

/-- 定理15.12 の三点モデルで、適合部分群は正規でないが剰余類は六つある。 -/
theorem card_classes :
    Nat.card (Pair observe (Fin 3) (Fin 3) ⧸ compatible observe (Iso.refl (Fin 3))) = 6 := by
  rw [Nat.card_congr permutations, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end Three

end SHIGURE.Transport.Endpoint
