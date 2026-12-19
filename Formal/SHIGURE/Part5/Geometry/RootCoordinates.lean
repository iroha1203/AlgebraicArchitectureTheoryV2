import Formal.SHIGURE.Part5.Geometry.RootPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# 補題D.1・D.6　有限自由代数上の冪等元の座標

## Implementation notes

根代数の冪等元の方程式を係数変更と両立する形で扱うため、任意の有限基底とそのスカラー拡大を使う。各係数環で根の次数から基底を取り直すと、零環への写像で次数が変わり得る。
-/

open Polynomial Module
open scoped TensorProduct
noncomputable section
namespace SHIGURE.FiniteRoot
variable {A E ι : Type*} [CommRing A] [CommRing E] [Algebra A E] [Fintype ι]
  (b : Basis ι A E) {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- 補題D.6 の有限自由代数の元を基底変更した基底で書く。 -/
def coordinates (B : Type*) [CommRing B] [Algebra A B] :
    (B ⊗[A] E) ≃ₗ[B] (ι → B) :=
  (b.baseChange B).equivFun

/-- 補題D.6 の座標は任意の純テンソルについて係数側のスカラー倍を取る。 -/
theorem coordinates_tmul (x : B) (y : E) (i : ι) :
    coordinates b B (x ⊗ₜ[A] y) i = b.repr y i • x :=
  b.baseChange_repr_tmul B x y i

/-- 補題D.6 の基底変更における座標の自然性。 -/
theorem coordinates_map (g : B →ₐ[A] C) (x : B ⊗[A] E) :
    coordinates b C (Algebra.TensorProduct.map g (AlgHom.id A E) x) =
      g ∘ coordinates b B x := by
  ext i
  induction x with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Function.comp_apply,
      coordinates_tmul, coordinates_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Function.comp_apply] at *; rw [hx, hy]

/-- 補題D.6 の冪等性を検査する有限個の方程式の左辺。 -/
def equations (f : ι → B) : ι → B :=
  let x := (coordinates b B).symm f
  coordinates b B (x * x - x)

/-- 補題D.6 の基底座標で方程式の左辺を計算する。 -/
theorem equations_eq (f : ι → B) :
    equations b f = coordinates b B
      ((coordinates b B).symm f * (coordinates b B).symm f - (coordinates b B).symm f) := rfl

/-- 補題D.6 の方程式の消滅は、元の代数での冪等性と同値。 -/
theorem equations_zero_iff (x : B ⊗[A] E) :
    equations b (coordinates b B x) = 0 ↔ IsIdempotentElem x := by
  rw [equations, LinearEquiv.symm_apply_apply]
  exact ((coordinates b B).map_eq_zero_iff).trans sub_eq_zero

end SHIGURE.FiniteRoot
