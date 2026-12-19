import Formal.SHIGURE.Part5.Diagnostics.PeriodKernel
import Formal.SHIGURE.Part5.Diagnostics.PeriodExtension
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# 定理16.15　完全ペアリングと双対同型

## Implementation notes

代表の延長で得られる向きの同型は有限次元性を使わない。逆向きも含む完全性で該当次数の有限次元性を用いる。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period
variable {Λ : Type v} [Field Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 の双対ホモロジーからの同型。体上で線形汎関数を延長できる。 -/
def dualHomologyEquiv :
    (dualChain D).homology n ≃ₗ[Λ] Dual Λ (D.homology n) :=
  LinearEquiv.ofBijective (pairing D n).flip ⟨flip_injective D n, flip_surjective D n⟩

/-- 定理16.15 の同型の評価は両方の類のペアリングに一致する。 -/
theorem dualHomologyEquiv_apply (y : (dualChain D).homology n) (x : D.homology n) :
    dualHomologyEquiv D n y x = pairing D n x y := rfl

/-- 定理16.15 の完全性。本文の有限次元性はこの次数の項だけで足りる。 -/
theorem perfect [FiniteDimensional Λ (D.X n)] : (pairing D n).IsPerfPair := by
  letI := Module.Finite.of_surjective (classOf D n) (classOf_surjective D n)
  exact LinearMap.IsPerfPair.of_injective (pairing_injective D n) (flip_injective D n)

end SHIGURE.Diagnostic.Period
