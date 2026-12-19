import Formal.SHIGURE.Part5.Diagnostics.TrianglePrimitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# 構成16.2a　面なし三角形の微分の階数

## Implementation notes

周期が零なら、辺 20 の値は辺 01 と辺 12 の値の和の符号を反転したものになる。
任意の診断係数環で各辺の値を復元できるように、体上の次元定理を使わずに
この式で微分の像を二つの自由な座標で表す。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Triangle

section Coordinates

variable (Λ : Type*) [CommRing Λ]

/-- 構成16.2a の `rangeDEquiv` に使う座標条件。定義16.1 の係数環上で
微分の像と周期の核の一致を三辺の和の式に移す。 -/
theorem mem_range_d_iff (z : Edges Λ) :
    z ∈ LinearMap.range ((input.complex Λ).d 0 1).hom ↔
      edgeEquiv Λ z 0 + edgeEquiv Λ z 1 + edgeEquiv Λ z 2 = 0 := by
  rw [range_d_eq_ker_period, ← period_eq_sum]
  exact LinearMap.mem_ker

/-- 構成16.2a の階数計算に使う線形同型。定義16.1 の診断係数環で、
三辺の周期が零という条件から第三の辺を復元する。 -/
def rangeDEquiv :
    LinearMap.range ((input.complex Λ).d 0 1).hom ≃ₗ[Λ] (Fin 2 → Λ) where
  toFun z i := edgeEquiv Λ z.val i.castSucc
  invFun u := ⟨(edgeEquiv Λ).symm ![u 0, u 1, -(u 0 + u 1)], by
    apply (mem_range_d_iff Λ _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact add_neg_cancel (u 0 + u 1)⟩
  left_inv z := by
    have hz := (mem_range_d_iff Λ z.val).mp z.property
    apply Subtype.ext
    apply (edgeEquiv Λ).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact neg_eq_of_add_eq_zero_right hz
  right_inv u := by
    funext i
    fin_cases i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 構成16.2a の同型 `rangeDEquiv` は定義16.1 の係数環で最初の二辺を読む。 -/
theorem rangeDEquiv_apply (z : LinearMap.range ((input.complex Λ).d 0 1).hom) (i : Fin 2) :
    rangeDEquiv Λ z i = edgeEquiv Λ z.val i.castSucc := rfl

/-- 構成16.2a の同型 `rangeDEquiv` の逆写像。定義16.1 の係数環で三辺の値を与える。 -/
theorem edgeEquiv_rangeDEquiv_symm_apply (u : Fin 2 → Λ) :
    edgeEquiv Λ ((rangeDEquiv Λ).symm u).val = ![u 0, u 1, -(u 0 + u 1)] :=
  (edgeEquiv Λ).apply_symm_apply _

end Coordinates

variable (Λ : Type*) [Field Λ]

/-- 構成16.2a の節末の体係数で、三角形の次数零の微分は階数 2 を持つ。 -/
theorem finrank_range_d :
    Module.finrank Λ (LinearMap.range ((input.complex Λ).d 0 1).hom) = 2 :=
  (rangeDEquiv Λ).finrank_eq.trans (Module.finrank_fin_fun Λ)

/-- 構成16.2a の節末の体係数で、唯一のラベルが三辺を支えるため一次の次元は 3。 -/
theorem finrank_one :
    Module.finrank Λ ((input.complex Λ).X 1) = 3 :=
  (edgeEquiv Λ).finrank_eq.trans (Module.finrank_fin_fun Λ)

end SHIGURE.Diagnostic.Triangle
