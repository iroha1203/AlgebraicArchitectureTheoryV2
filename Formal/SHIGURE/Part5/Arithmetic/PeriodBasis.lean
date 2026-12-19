import Formal.SHIGURE.Part5.Arithmetic.PeriodFree

/-!
# 命題C.9　双対整数ホモロジーの自由部分の基底と周期

## Implementation notes

双対サイクルから自由部分への全射を使い、有限生成性と基底の代表元を同時に得る。
周期の検出には整数値線形写像 `onFree` を使う。実数化すると整数周期の値を別途比較する
必要があるため、ここでは整数上で基底による線形写像の一意性を適用する。
-/

open CategoryTheory Module
universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

/-- 命題C.9 の基底選択を実現する `freeClass` の補題。定理C.7 から引き継ぐ
各項の有限整数基底を `G.basis` から取り、ねじれを除いた商の自由性を PID 上で導く。 -/
theorem exists_cycle_basis (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ) (G : Metric C) :
    ∃ (β : ℕ) (c : Fin β → Cycle C n) (b : Basis (Fin β) ℤ (FreePart C n)),
      ∀ i, freeClass C n (c i) = b i := by
  classical
  have hs : Function.Surjective (freeClass C n) :=
    (Submodule.mkQ_surjective _).comp (chainClass_surjective (dualChain C) n)
  haveI : Module.Finite ℤ ((dualChain C).X n) := Module.Finite.of_basis (G.basis n).dualBasis
  haveI := Module.Finite.of_surjective (freeClass C n) hs
  haveI : IsTorsionFree ℤ (FreePart C n) := by
    rw [Subsingleton.elim (AddCommGroup.toIntModule (FreePart C n))
      (Submodule.Quotient.module (Submodule.torsion ℤ ((dualChain C).homology n)))]
    exact Submodule.QuotientTorsion.instIsTorsionFree
  haveI : Module.Free ℤ (FreePart C n) := Module.free_of_finite_type_torsion_free'
  let b := finBasis ℤ (FreePart C n)
  exact ⟨_, fun i => (hs (b i)).choose, b, fun i => (hs (b i)).choose_spec⟩

/-- 命題C.9 の周期検出に使う `onFree` の補題。本文の基底とその代表 `c` は
`exists_cycle_basis` で選べる。整数コサイクル `z` に非零の整数周期が存在する段階
（`hz`）から、選んだ基底のいずれかでも周期が非零となることを導く。 -/
theorem exists_basis_period (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ) {ι : Type*}
    (c : ι → Cycle C n) (b : Basis ι ℤ (FreePart C n))
    (hb : ∀ i, freeClass C n (c i) = b i) (z : Closed C n)
    (hz : ∃ x : Cycle C n, x.val z.val ≠ 0) : ∃ i, (c i).val z.val ≠ 0 := by
  obtain ⟨x, hx⟩ := hz
  by_contra! h
  have he : onFree C n z = 0 := by
    apply b.ext
    intro i
    rw [← hb i, onFree_apply, h i, LinearMap.zero_apply]
  exact hx ((onFree_apply C n z x).symm.trans (LinearMap.congr_fun he (freeClass C n x)))

end Period

end SHIGURE.IntegerRegulator
