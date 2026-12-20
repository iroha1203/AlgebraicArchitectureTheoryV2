import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cochain
import Formal.SHIGURE.Part5.Diagnostics.CellComplex
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 構成20.8　面のない診断複体の H¹ と端点差の余核

## Implementation notes

定義16.1 の整数次数の複体と `Diagnostic.classOf` を使う。面のないグラフでは
辺関数をそのまま閉元にできる。商空間の次元比較だけでは代表の対応を指定できないので、
標準射の核と全射性から線形同値を構成する。
-/

namespace SHIGURE.Coarsening

open Diagnostic
universe u

noncomputable section

variable (K : Cells.{u}) [IsEmpty K.F]

/-- 構成20.8 の任意の辺関数を定義16.1 の閉元として読む。 -/
def edgeCocycle :
    (K.E → ℚ) →ₗ[ℚ] LinearMap.ker ((K.cochains ℚ).d 1 (1 + 1)).hom where
  toFun z := ⟨z, by
    rw [LinearMap.mem_ker]
    change ((K.cochains ℚ).d 1 2).hom z = 0
    rw [Cells.cochains_d_one]
    exact funext fun f => isEmptyElim f⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- `edgeCocycle` の値は元の辺関数。 -/
theorem edgeCocycle_val (z : K.E → ℚ) : (edgeCocycle K z).val = z := rfl

/-- 構成20.8 の辺関数から第16章の一次コホモロジーへの標準射。 -/
def edgeClass : (K.E → ℚ) →ₗ[ℚ] ((K.cochains ℚ).homology 1) :=
  (Diagnostic.classOf (K.cochains ℚ) 1).comp (edgeCocycle K)

/-- `edgeClass` はすべての一次の類を与える。 -/
theorem edgeClass_surjective : Function.Surjective (edgeClass K) := by
  intro x
  obtain ⟨z, rfl⟩ := Diagnostic.classOf_surjective (K.cochains ℚ) 1 x
  exact ⟨z.val, rfl⟩

/-- 構成20.8 の標準射の核の計算。第16章の零性判定を零次微分の像に移す。 -/
theorem edgeClass_zero (z : K.E → ℚ) :
    edgeClass K z = 0 ↔ ∃ x, K.d0 ℚ x = z := by
  rw [edgeClass, LinearMap.comp_apply, Diagnostic.classOf_eq_zero_iff]
  change z ∈ LinearMap.range ((K.cochains ℚ).d 0 1).hom ↔ _
  rw [Cells.cochains_d_zero]
  rfl

/-- 構成20.8 の一次の余核表示と定義16.1 のコホモロジーの線形同値。 -/
def h1Equiv : Coker K ≃ₗ[ℚ] ((K.cochains ℚ).homology 1) :=
  let f : Coker K →ₗ[ℚ] ((K.cochains ℚ).homology 1) :=
    (LinearMap.range (K.d0 ℚ)).liftQ (edgeClass K) (fun z h => (edgeClass_zero K z).mpr h)
  LinearEquiv.ofBijective f (by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := classOf_surjective K a
      obtain ⟨y, rfl⟩ := classOf_surjective K b
      apply (classOf_eq x y).mpr
      rw [← edgeClass_zero, map_sub, sub_eq_zero]
      exact h
    · intro x
      obtain ⟨z, hz⟩ := edgeClass_surjective K x
      exact ⟨classOf K z, hz⟩)

/-- `h1Equiv` は同じ辺関数で表した類を対応させる。 -/
theorem h1Equiv_classOf (z : K.E → ℚ) :
    h1Equiv K (classOf K z) = Diagnostic.classOf (K.cochains ℚ) 1 (edgeCocycle K z) := rfl

end
end SHIGURE.Coarsening
