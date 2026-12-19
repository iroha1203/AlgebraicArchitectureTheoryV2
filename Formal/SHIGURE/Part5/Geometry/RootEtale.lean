import Formal.SHIGURE.Part5.Geometry.RootRepresent
import Formal.SHIGURE.Part5.Geometry.RootNilpotent
import Mathlib.RingTheory.Etale.Basic

/-!
# 補題D.1・D.6　冪等元のパラメータ環のエタール性

## Implementation notes

係数変更の前後で同じ有限基底を使い、座標方程式と冪等元の一意持ち上げを比較する。ヤコビ行列の逆を成分ごとに計算する必要がないので、標数や階数の仮定も加えずに済む。
-/

open Polynomial Module
open scoped TensorProduct
noncomputable section
namespace SHIGURE.FiniteRoot
variable {A E ι : Type*} [CommRing A] [CommRing E] [Algebra A E] [Fintype ι]
  (b : Basis ι A E) {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- 補題D.6 の解スキームは基底変更した有限自由代数の冪等元を分類する。 -/
def idempotents (B : Type*) [CommRing B] [Algebra A B] :
    (Parameter b →ₐ[A] B) ≃ {x : B ⊗[A] E // IsIdempotentElem x} :=
  (parameterEquiv b B).trans ((coordinates b B).symm.toEquiv.subtypeEquiv (by
    intro x
    change equations b x = 0 ↔ IsIdempotentElem ((coordinates b B).symm x)
    rw [← equations_zero_iff b, LinearEquiv.apply_symm_apply]))

/-- 補題D.6 の冪等元の座標を表現環の変数から読む。 -/
theorem coordinates_idempotents (f : Parameter b →ₐ[A] B) :
    coordinates b B (idempotents b B f).val = (parameterEquiv b B f).val :=
  (coordinates b B).apply_symm_apply _

/-- 補題D.6 の冪等元を分類する同値は任意の係数変更と可換。 -/
theorem idempotents_comp (f : Parameter b →ₐ[A] B) (g : B →ₐ[A] C) :
    (idempotents b C (g.comp f)).val =
      Algebra.TensorProduct.map g (AlgHom.id A E) (idempotents b B f).val := by
  apply (coordinates b C).injective
  rw [coordinates_idempotents, coordinates_map, coordinates_idempotents, parameterEquiv_comp]

/-- 補題D.6 の冪等元に対応する射の一意持ち上げ。試験イデアルは形式エタール性の定義に従う。 -/
theorem lift_parameter (I : Ideal B) (hI : I ^ 2 = ⊥) (f : Parameter b →ₐ[A] B ⧸ I) :
    ∃! g : Parameter b →ₐ[A] B, (Ideal.Quotient.mkₐ A I).comp g = f := by
  let e := idempotents b (B ⧸ I) f
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := lift_idempotent I hI e.val e.property
  let y := (idempotents b B).symm ⟨x,hx⟩
  refine ⟨y, ?_, ?_⟩
  · apply (idempotents b (B ⧸ I)).injective
    apply Subtype.ext
    rw [idempotents_comp, show idempotents b B y = ⟨x,hx⟩ from
      (idempotents b B).apply_symm_apply _]
    exact he
  · intro g hg
    apply (idempotents b B).injective
    rw [show idempotents b B y = ⟨x,hx⟩ from (idempotents b B).apply_symm_apply _]
    apply Subtype.ext
    apply hu
    exact ⟨(idempotents b B g).property, by rw [← idempotents_comp, hg]⟩

/-- 補題D.6 の冪等元のパラメータ環は、有限自由基底の存在だけでエタールになる。 -/
theorem etale_parameter : Algebra.Etale A (Parameter b) := by
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, finitePresentation b⟩
  intro B _ _ I hI
  exact (Function.bijective_iff_existsUnique _).mpr (lift_parameter b I hI)

end SHIGURE.FiniteRoot
