import Formal.SHIGURE.Part5.Geometry.RootTensor

/-!
# 補題D.1・D.6　根代数の係数変更の核

## Implementation notes

幾何点への写像は剰余体の拡大を含むため、商写像に限ると適用できない。
元の多項式の冪基底をスカラー拡大し、`tensorEquiv` によって商代数の元を
その座標で調べる。次数零の場合にも同じ議論で空の基底展開を扱える。
-/

open Polynomial
namespace SHIGURE.FiniteRoot

variable {A : Type*} [CommRing A] {P : A[X]} {B : Type*} {C : Type*}
  [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- 補題D.6 の冪等元の持ち上げの一意性に用いる `AdjoinRoot.map` の核の計算。
本文のモニック性から有限基底を得る。任意の係数変更の間の射 `g` に対し、
根代数での核は係数環での核を拡大したイデアルである。 -/
theorem ker_adjoinRoot_map (h : P.Monic) (g : B →ₐ[A] C) :
    RingHom.ker (AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g)) =
      (RingHom.ker g.toRingHom).map (algebraMap B (AdjoinRoot (P.map (algebraMap A B)))) := by
  apply le_antisymm
  · intro z hz
    let e := (AdjoinRoot.powerBasis' h).basis
    have hc := coordinates_tensorEquiv_symm_map e g z
    rw [RingHom.mem_ker.mp hz, map_zero, map_zero] at hc
    rw [← AlgEquiv.apply_symm_apply (tensorEquiv P B) z,
      ← (e.baseChange B).sum_equivFun ((tensorEquiv P B).symm z), map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_smul, Algebra.smul_def]
    apply Ideal.mul_mem_right
    apply Ideal.mem_map_of_mem
    exact RingHom.mem_ker.mpr (congrFun hc.symm i)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.map_of, RingHom.mem_ker.mp hx, map_zero]

end SHIGURE.FiniteRoot
