import Formal.SHIGURE.Part5.Diagnostics.PeriodPerfect

/-!
# 定理16.15　指定した周期による零性判定

## Implementation notes

指定したサイクルの張る空間を消す線形汎関数を完全性でコホモロジー類に戻す。両方向とも全ての類についての零性判定を使う。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period
variable {Λ : Type v} [Field Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 直後の必要十分条件。本文の各次数有限次元性のうち指定次数を使う。
選んだ双対サイクルの族に重複を許し、族の有限性は仮定しない。 -/
theorem separates_iff_span [FiniteDimensional Λ (D.X n)] {I : Type*} (z : I → Cycle D n) :
    (∀ x : D.homology n, (∀ i, pairing D n x (chainClass _ n (z i)) = 0) → x = 0) ↔
      Submodule.span Λ (Set.range (fun i => chainClass _ n (z i))) = ⊤ := by
  let U := Submodule.span Λ (Set.range (fun i => chainClass _ n (z i)))
  constructor
  · intro h
    haveI := perfect D n
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro φ hφ
    obtain ⟨x, rfl⟩ := (LinearMap.IsPerfPair.bijective_left (pairing D n)).surjective φ
    have hx := h x fun i =>
      (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨i,rfl⟩)
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  · intro h x hx
    have le : U ≤ (pairing D n x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hx i
    apply (eq_zero_iff_forall_pairing D n x).mpr
    intro a
    exact le (show chainClass _ n a ∈ U by rw [show U = ⊤ from h]; trivial)

end SHIGURE.Diagnostic.Period
