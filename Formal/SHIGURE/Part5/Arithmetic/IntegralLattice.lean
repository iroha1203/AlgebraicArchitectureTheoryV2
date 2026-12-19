import Formal.SHIGURE.Part5.Arithmetic.BasedChange
import Formal.SHIGURE.Part5.Arithmetic.LatticePositive

/-!
# 定理C.7　実係数化した整数格子

## Implementation notes

整数元を実内積座標へ送った像を格子とする。整数基底の取り替えで像が変わらないように基底と独立に定義し、離散性と実線形包を示す際に基底を使う。
-/

open Module TensorProduct
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)

/-- 定理C.7 の整数元を選択した実内積の座標へ送る写像。 -/
def embed : C.X n →ₗ[ℤ] V :=
  (j.toLinearMap.restrictScalars ℤ).comp
    (TensorProduct.mk ℤ ℝ (C.X n) (1 : ℝ))

/-- 定理C.7 の整数元を実テンソル積で計算する。 -/
theorem embed_apply (x : C.X n) : embed C n j x = j ((1 : ℝ) ⊗ₜ[ℤ] x) := rfl

/-- 定理C.7 で体積 ν を測る格子。 -/
abbrev integralLattice : Submodule ℤ V := LinearMap.range (embed C n j)

variable {I : Type*} (b : Basis I ℤ (C.X n))

include b in
/-- 定理C.7 の整数元の埋め込みは単射。本文の整数基底で座標を比較する。 -/
theorem embed_injective : Function.Injective (embed C n j) := by
  intro x y h
  rw [embed_apply, embed_apply] at h
  have e := j.injective h
  apply b.repr.injective
  ext i
  have hi := congrArg (fun v => (b.baseChange ℝ).repr v i) e
  simp only [Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one, Int.cast_inj] at hi
  exact hi

/-- 定理C.7 の整数格子を係数変更した基底の整数線形包で表す。 -/
theorem integralLattice_eq :
    integralLattice C n j = Submodule.span ℤ (Set.range ((b.baseChange ℝ).map j)) := by
  have e : ⇑((b.baseChange ℝ).map j) = embed C n j ∘ b := by
    funext i
    rw [Basis.map_apply, Basis.baseChange_apply]
    rfl
  rw [e, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

include b in
/-- 定理C.7 の整数格子は全格子。離散性には本文の有限基底を使う。 -/
theorem integralLattice_full [Finite I] :
    ∃ _ : DiscreteTopology (integralLattice C n j), IsZLattice ℝ (integralLattice C n j) := by
  rw [integralLattice_eq C n j b]
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.IntegerRegulator
