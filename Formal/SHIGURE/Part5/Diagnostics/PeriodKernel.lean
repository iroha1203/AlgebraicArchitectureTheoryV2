import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 定理16.15　周期による零性判定とペアリングの両側の単射性

## Implementation notes

双対サイクルは直前の微分の像を消す汎関数の全体であり、双対微分の像は
コサイクルを消す汎関数の全体である。体上のこの二つの等式を使うと、
有限次元での次元比較を経ずに両側の単射性を示せる。系16.16a で使う零性判定には、
代表元に直接作用する式と指定したコホモロジー類に関する式を用意する。
-/

universe u v

namespace SHIGURE.Diagnostic.Period

variable {Λ : Type v} [Field Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 の `classOf` に対する零性判定。本文の体上では、微分の像を消す
線形汎関数の全体がその像への所属を判定する。 -/
theorem classOf_eq_zero_iff_forall_eval (x : Closed D n) :
    classOf D n x = 0 ↔ ∀ z : Cycle D n, z.val x.val = 0 := by
  rw [classOf_eq_zero_iff, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff,
    ← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  exact ⟨fun h z => h z.val z.property, fun h φ hφ => h ⟨φ, hφ⟩⟩

/-- 定理16.15 の全双対サイクルによる零性判定。本文の体上の複体と指定類を取り、
`classOf_surjective` で代表元を得る。 -/
theorem eq_zero_iff_forall_pairing (x : D.homology n) :
    x = 0 ↔ ∀ z : Cycle D n, pairing D n x (chainClass (dualChain D) n z) = 0 := by
  obtain ⟨u, rfl⟩ := classOf_surjective D n x
  refine (classOf_eq_zero_iff_forall_eval D n u).trans (forall_congr' fun z => ?_)
  rw [pairing_class D n u z]

/-- 定理16.15 の完全性を支える左単射性。本文の体上で全周期による零性判定を使う。 -/
theorem pairing_injective : Function.Injective (pairing D n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact (eq_zero_iff_forall_pairing D n x).mpr fun z =>
    LinearMap.congr_fun hx (chainClass (dualChain D) n z)

/-- 定理16.15 の完全性を支える右単射性。本文の体上で線形汎関数が延長できるため、
コサイクルを消す汎関数は双対微分の像に属する。 -/
theorem flip_injective : Function.Injective (pairing D n).flip := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  obtain ⟨z, rfl⟩ := chainClass_surjective (dualChain D) n y
  rw [chainClass_eq_zero_iff]
  change z.val ∈ (D.d n (n+1)).hom.dualMap.range
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  intro x hx
  let u : Closed D n := ⟨x, hx⟩
  exact (pairing_class D n u z).symm.trans (LinearMap.congr_fun hy (classOf D n u))

end SHIGURE.Diagnostic.Period
