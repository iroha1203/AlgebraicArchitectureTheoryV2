import Formal.SHIGURE.Part5.Geometry.RootCoordinates
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Idempotents

/-!
# 補題D.6　冪等元の方程式の形式的エタール性に使う一意持ち上げ

## Implementation notes

補題D.6 の方程式が定める解スキームを、二乗が零のイデアルによる商で検査する。
テンソル積の右完全性により、商写像をテンソルした射の核はもとのイデアルの拡大である。
基底ごとの積の展開を省けるため、ここでは有限自由性を使わず可換代数全般で示す。
-/

open scoped TensorProduct
namespace SHIGURE.FiniteRoot

variable {A B E : Type*} [CommRing A] [CommRing B] [CommRing E] [Algebra A B] [Algebra A E]

variable (A E) in
/-- 補題D.6 の冪等元の持ち上げを支える補題。二乗零の試験イデアルを使うと、
任意の可換代数をテンソルした後も商写像の核は二乗零となる。 -/
theorem tensor_quotient_ker_sq (I : Ideal B) (hI : I ^ 2 = ⊥) :
    RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A E)) ^ 2 = ⊥ := by
  have hk : RingHom.ker (Ideal.Quotient.mkₐ A I) = I := Ideal.Quotient.mkₐ_ker A I
  rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective A I),
    hk, ← Ideal.map_pow, hI, Ideal.map_bot]

/-- 補題D.6 の方程式の解は任意の二乗零拡大に沿って一意に持ち上がる。
試験イデアルの条件から `tensor_quotient_ker_sq` により核の冪零性を得る。 -/
theorem lift_idempotent (I : Ideal B) (hI : I ^ 2 = ⊥) (e : (B ⧸ I) ⊗[A] E)
    (he : IsIdempotentElem e) :
    ∃! x : B ⊗[A] E, IsIdempotentElem x ∧
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A E) x = e := by
  let f := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A E)
  have hf : Function.Surjective f :=
    Algebra.TensorProduct.map_surjective _ _ (Ideal.Quotient.mkₐ_surjective A I)
      Function.surjective_id
  refine existsUnique_isIdempotentElem_eq_of_ker_isNilpotent f.toRingHom ?_ e (hf e) he
  intro x hx
  refine ⟨2, ?_⟩
  have hx₂ : x ^ 2 ∈ RingHom.ker f ^ 2 := Ideal.pow_mem_pow hx 2
  rw [show RingHom.ker f ^ 2 = ⊥ from tensor_quotient_ker_sq A E I hI] at hx₂
  exact hx₂

end SHIGURE.FiniteRoot
