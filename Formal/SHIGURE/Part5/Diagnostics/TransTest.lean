import Formal.SHIGURE.Part5.Diagnostics.TransBase
import Formal.SHIGURE.Part5.Diagnostics.LocalCircuit
import Formal.SHIGURE.Part5.Diagnostics.BlockMixed

/-!
# 定理16.6　三角形による代表と適合条件の検査

## Implementation notes

例16.7 の垂直な一周で代表を区別する。水平成分との相殺は混在面を持つ構成16.2a の細分で検査する。
-/

open CategoryTheory CategoryTheory.Limits
open Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の一周を検出する退化部分のコチェインの垂直成分。 -/
def unitVertical : Dual ℚ (Ev collapse) :=
  unitClosed.val.comp (LinearMap.inl ℚ _ _)

/-- 例16.7 の適合空間の非零元は垂直成分で表せる。 -/
theorem unit_represents : Represents collapse compatible unitCompatible unitVertical := by
  constructor
  · intro x
    have h : x = 0 := Finsupp.ext fun f => f.val.elim
    rw [h, map_zero, map_zero]
  · exact relationEquiv_class collapse compatible unitClosed

/-- 例16.7 の同じ適合空間の元は零コチェインでは表せない。 -/
theorem zero_not_represents : ¬ Represents collapse compatible unitCompatible 0 := by
  intro h
  have e := h.2 circuit
  rw [unit_circuit, LinearMap.zero_apply] at e
  norm_num at e

/-- 例16.7 の適合空間の元に連結射を適用すると標準の連結射で計算できる。 -/
theorem τ_unit : τ collapse compatible unitCompatible =
    connect collapse compatible (classOf (Q collapse compatible) 1 unitClosed) :=
  τ_relation _ _ _

end Point

namespace MixedExample

/-- 定理16.6 の零コチェイン同士の相殺条件は混在面でも成立する。 -/
theorem zero_balances : Balances (Ordered.map (cut 2)) 0 0 :=
  fun _ => (neg_zero : -(0 : ℚ) = 0).symm

/-- 定理16.6 の垂直辺での値が 1 なら、この細分の混在面では水平成分を零にできない。 -/
theorem one_not_balances :
    ¬ Balances (Ordered.map (cut 2)) (llift ℚ ℚ ℚ _ (fun _ => 1)) 0 := by
  intro h
  let m := Ordered.map (cut 2)
  let hm := Ordered.map_compatible (monotone_cut 2)
  let f : OverMixed m bridge := ⟨triangle,rfl,rfl⟩
  have e := h (single (asMixed m f) 1)
  rw [D_single m hm f, LinearMap.zero_apply] at e
  have g := congrFun ((llift ℚ ℚ ℚ (VerticalEdge m)).symm_apply_apply
    (fun _ => (1 : ℚ))) (collapsedSide m hm f)
  change llift ℚ ℚ ℚ _ (fun _ => 1) (single (collapsedSide m hm f) 1) = (1 : ℚ) at g
  rw [g] at e
  norm_num at e

end MixedExample

end SHIGURE.Diagnostic.Image
