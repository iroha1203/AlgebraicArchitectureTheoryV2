import Formal.SHIGURE.Part5.Geometry.JumpStalk

/-!
# 例16.11　実際の幾何点の茎における一次診断の二方向の跳躍

## Implementation notes

操作から生成した同一の層複体を各幾何点で評価する。零点とその補集合での線形同型は
任意の診断係数環に対して構成し、最後の次元計算でのみ体を用いる。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Jump
open RootFamily

variable {k Ω : Type} [CommRing k] [Field Ω] [IsAlgClosed Ω] (Λ : Type)
  (x : Spec (.of Ω) ⟶ Spec (.of k[X]))

section Ring
variable [CommRing Λ]

/-- 例16.11 の増加例の非零点。一次の類はすべて消える。 -/
theorem subsingleton_riseFiber (h : atPoint x X ≠ 0) :
    Subsingleton ((riseFiber Λ x).homology 1) := by
  let e := ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (riseFiberIso Λ x)).toLinearEquiv
  have hs := subsingleton_rise (ULift.up.{1} (atPoint x X)) Λ
    (fun e => h (congrArg ULift.down e))
  exact @Function.Injective.subsingleton _ _ _ e.injective hs

/-- 例16.11 の増加例の零点。一周和が唯一の座標を与える。 -/
def riseFiberZero (h : atPoint x X = 0) : (riseFiber Λ x).homology 1 ≃ₗ[Λ] Λ :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (riseFiberIso Λ x)).toLinearEquiv.trans
    (riseZero _ Λ (congrArg ULift.up h))

/-- 例16.11 の減少例の非零点。二つの一周和を独立に取れる。 -/
def fallFiberNonzero (h : atPoint x X ≠ 0) :
    (fallFiber Λ x).homology 1 ≃ₗ[Λ] (Bool → Λ) :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (fallFiberIso Λ x)).toLinearEquiv.trans
    (fallNonzero _ Λ (fun e => h (congrArg ULift.down e)))

/-- 例16.11 の減少例の零点。二つの値が合流して一つの周期が残る。 -/
def fallFiberZero (h : atPoint x X = 0) : (fallFiber Λ x).homology 1 ≃ₗ[Λ] Λ :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (fallFiberIso Λ x)).toLinearEquiv.trans
    (fallZero _ Λ (congrArg ULift.up h))

end Ring

variable [Field Λ]

/-- 例16.11 の増加例の一次診断次元。幾何点の体と診断係数体は独立。 -/
theorem finrank_riseFiber [DecidableEq Ω] :
    Module.finrank Λ ((riseFiber Λ x).homology 1) = if atPoint x X = 0 then 1 else 0 := by
  split
  · rename_i h
    exact (riseFiberZero Λ x h).finrank_eq.trans (Module.finrank_self Λ)
  · rename_i h
    haveI := subsingleton_riseFiber Λ x h
    exact Module.finrank_zero_of_subsingleton

/-- 例16.11 の減少例の一次診断次元。合流前の二つの周期は Bool で区別する。 -/
theorem finrank_fallFiber [DecidableEq Ω] :
    Module.finrank Λ ((fallFiber Λ x).homology 1) = if atPoint x X = 0 then 1 else 2 := by
  split
  · rename_i h
    exact (fallFiberZero Λ x h).finrank_eq.trans (Module.finrank_self Λ)
  · rename_i h
    rw [(fallFiberNonzero Λ x h).finrank_eq, Module.finrank_pi, Fintype.card_bool]

end SHIGURE.Diagnostic.Jump
