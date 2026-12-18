import Formal.SHIGURE.Part5.Transport.Presentation
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# 定理14.2　テンソル方式の局所自由座標と基底変更

## Implementation notes

局所自由化に用いる任意の係数代数 A を許し、その上で選んだ自由座標を B へ引き戻す。
二つの主開集合の重なりもこの形で扱える。各基底の長さを独立に取ることで、
大域的な一定階数や環の非自明性を仮定せずに済む。座標変換は実際の線形同型を
係数拡張して作る。変換後の行列を別途与えると元の基底との対応が失われる。
-/

noncomputable section
universe u
namespace SHIGURE.Transport

open TensorProduct TensorProduct.AlgebraTensorModule

section Frame

variable {A N : Type u} [CommRing A] [AddCommGroup N] [Module A N]
  (B : Type u) [CommRing B] [Algebra A B] {n m : ℕ}
  (e : N ≃ₗ[A] (Fin n → A))

/-- 定理14.2 の基底を選んだ局所比較。第4章の順序で係数を左の因子に置く。 -/
def tensorFrame : B ⊗[A] N ≃ₗ[B] (Fin n → B) :=
  (e.baseChange A B _ _).trans (piScalarRight A B B (Fin n))

/-- 局所比較の各成分は元の座標を環射で送り、純テンソルの係数を掛けて得る。 -/
theorem tensorFrame_tmul (b : B) (x : N) :
    tensorFrame B e (b ⊗ₜ[A] x) = fun i => algebraMap A B (e x i) * b := by
  change piScalarRight A B B (Fin n) (b ⊗ₜ[A] e x) = _
  rw [piScalarRight_apply, piScalarRightHom_tmul]
  simp only [Algebra.smul_def]

/-- 定理14.2 の局所自由座標を任意の関係で割ると、生成元表示の比較と可換になる。 -/
theorem tensorFrame_mkQ (K : Submodule A (Fin n → A)) (z : B ⊗[A] N) :
    (presentationRelations B K).mkQ (tensorFrame B e z) =
      presentationEquiv B K ((K.mkQ.comp e.toLinearMap).baseChange B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x =>
    rw [tensorFrame_tmul, LinearMap.baseChange_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, presentationEquiv_tmul_mkQ]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- 定理14.2 の重なり上での基底変更。元の変換を係数拡張した写像が
局所比較の二つの経路を結ぶ。任意のベクトルに対する等式。 -/
theorem tensorFrame_change (f : N ≃ₗ[A] (Fin m → A)) (z : B ⊗[A] N) :
    piScalarRight A B B (Fin m)
      (((e.symm.trans f).toLinearMap.baseChange B)
        ((piScalarRight A B B (Fin n)).symm (tensorFrame B e z))) =
      tensorFrame B f z := by
  change piScalarRight A B B (Fin m)
    (((e.symm.trans f).toLinearMap.baseChange B)
      ((piScalarRight A B B (Fin n)).symm
        (piScalarRight A B B (Fin n) ((e.baseChange A B _ _) z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x =>
    rw [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- 基底変換の第 j 列を任意の新しい係数で掛けた結果を座標ごとに計算する。 -/
theorem tensorFrame_change_column (f : N ≃ₗ[A] (Fin m → A)) (j : Fin n) (b : B) :
    tensorFrame B f ((tensorFrame B e).symm (Pi.single j b)) =
      fun i => algebraMap A B (f (e.symm (Pi.single j 1)) i) * b := by
  have inv : (tensorFrame B e).symm (Pi.single j b) = b ⊗ₜ[A] e.symm (Pi.single j 1) := by
    apply (tensorFrame B e).injective
    rw [LinearEquiv.apply_symm_apply]
    change Pi.single j b = piScalarRight A B B (Fin n) (b ⊗ₜ[A] e (e.symm (Pi.single j 1)))
    rw [LinearEquiv.apply_symm_apply, ← piScalarRight_symm_single A B B, LinearEquiv.apply_symm_apply]
  rw [inv, tensorFrame_tmul]

end Frame

section Chart

variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] (B : Type u) [CommRing B]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {n : ℕ} (e : A ⊗[R] M ≃ₗ[A] (Fin n → A))

/-- 定理14.2 の局所自由化を経由する比較。重なりの係数環 B 上の担体を共通に取る。 -/
def tensorChart : B ⊗[R] M ≃ₗ[B] (Fin n → B) :=
  (cancelBaseChange R A B B M).symm.trans (tensorFrame B e)

/-- 大域担体の元を局所自由化した後で係数を送る計算式。 -/
theorem tensorChart_tmul (b : B) (x : M) :
    tensorChart B e (b ⊗ₜ[R] x) =
      fun i => algebraMap A B (e ((1 : A) ⊗ₜ[R] x) i) * b :=
  tensorFrame_tmul B e b _

/-- 異なる自由化環の基底を共通の重なりへ移すと、座標変換は三重の重なりで合成する。 -/
theorem tensorChart_cocycle {D E : Type u} [CommRing D] [CommRing E]
    [Algebra R D] [Algebra R E] [Algebra D B] [Algebra E B]
    [IsScalarTower R D B] [IsScalarTower R E B] {m l : ℕ}
    (f : D ⊗[R] M ≃ₗ[D] (Fin m → D)) (g : E ⊗[R] M ≃ₗ[E] (Fin l → E)) :
    ((tensorChart B e).symm.trans (tensorChart B f)).trans
        ((tensorChart B f).symm.trans (tensorChart B g)) =
      (tensorChart B e).symm.trans (tensorChart B g) := by
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end Chart

end SHIGURE.Transport
