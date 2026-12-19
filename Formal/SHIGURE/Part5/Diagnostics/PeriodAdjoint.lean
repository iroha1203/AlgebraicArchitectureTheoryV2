import Formal.SHIGURE.Part5.Diagnostics.PeriodPair

/-!
# 定理16.15　双対チェイン写像の反変性と周期の比較

## Implementation notes

本文の比較式は代表元での線形汎関数の合成から従う。両側の標準射の全射性を使い、
同じ代表元で二つの誘導射を計算する。基底や代表元の切断を選ぶ必要がないため、
本文の体から可換環まで係数を広げ、有限次元性を仮定せずに示す。
-/

open CategoryTheory HomologicalComplex

universe u v
namespace SHIGURE.Diagnostic.Period

variable {Λ : Type v} [CommRing Λ] {D E K : CochainComplex (ModuleCat.{u} Λ) ℤ}

/-- 定理16.15 の `dualChainMap` の API。本文の比較に恒等射を取ると、
各次数の線形汎関数はそのまま引き戻される。 -/
theorem dualChainMap_id (D : CochainComplex (ModuleCat.{u} Λ) ℤ) :
    dualChainMap (𝟙 D) = 𝟙 (dualChain D) := by
  ext n z x
  rfl

/-- 定理16.15 の `dualChainMap` の API。本文の比較を二つ合成すると、
線形汎関数の引き戻しは逆順に合成される。 -/
theorem dualChainMap_comp (F : D ⟶ E) (G : E ⟶ K) :
    dualChainMap (F ≫ G) = dualChainMap G ≫ dualChainMap F := by
  ext n z x
  rfl

/-- 定理16.15 の比較随伴式。本文の任意のコチェイン写像と両側の類について、
商への降下は `pairing_class`、誘導射の計算は両側の標準射の自然性による。 -/
theorem adjoint (F : D ⟶ E) (n : ℤ) (x : D.homology n) (y : (dualChain E).homology n) :
    pairing E n (homologyMap F n x) y =
      pairing D n x (homologyMap (dualChainMap F) n y) := by
  obtain ⟨u, rfl⟩ := classOf_surjective D n x
  obtain ⟨z, rfl⟩ := chainClass_surjective (dualChain E) n y
  rw [homologyMap_classOf, homologyMap_chainClass, pairing_class, pairing_class,
    mapCocycle_val, mapCycle_val]
  exact (dualChainMap_apply F n z.val u.val).symm

end SHIGURE.Diagnostic.Period
