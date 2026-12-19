import Formal.SHIGURE.Part5.Arithmetic.MetricTerms
import Formal.SHIGURE.Part5.Diagnostics.PeriodPerfect

/-!
# 命題C.9　整数周期と双対ホモロジーの自由部分

## Implementation notes

定理16.15 の双対チェイン複体と評価を用いる。整数では完全性を前提にせず、評価先が無ねじれであることから双対ホモロジーの商に評価を降ろす。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

variable (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)

/-- 命題C.9 の双対整数ホモロジーのねじれを除いた商。 -/
abbrev FreePart := (dualChain C).homology n ⧸ Submodule.torsion ℤ ((dualChain C).homology n)

/-- 命題C.9 の整数サイクルが定める自由部分の類。 -/
def freeClass : Cycle C n →ₗ[ℤ] FreePart C n :=
  (Submodule.torsion ℤ ((dualChain C).homology n)).mkQ.comp (chainClass (dualChain C) n)

/-- 命題C.9 の整数周期は自由部分を経由する。 -/
def onFree (z : Closed C n) : FreePart C n →ₗ[ℤ] ℤ :=
  (Submodule.torsion ℤ ((dualChain C).homology n)).liftQ (pairing C n (classOf C n z)) (by
    intro x hx
    obtain ⟨m, hm⟩ := hx
    have h := ((pairing C n (classOf C n z)).map_smul m.val x).symm.trans
      ((congrArg (pairing C n (classOf C n z)) hm).trans (map_zero _))
    exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero m))

/-- 命題C.9 の周期の代表元での計算式。 -/
theorem onFree_apply (z : Closed C n) (c : Cycle C n) :
    onFree C n z (freeClass C n c) = c.val z.val :=
  pairing_class C n z c

end Period

end SHIGURE.IntegerRegulator
