import Formal.SHIGURE.Part5.Arithmetic.PeriodFree

/-!
# 命題C.9　非零調和射影を検出する整数周期

## Implementation notes

実サイクルを整数サイクルで張る議論の代わりに、実微分像の逆像で整数項全体を割る。
この逆像は飽和しているので商は有限自由であり、非零元を整数値の線形汎関数で分離できる。
項全体から商を取ることで、コサイクル上の汎関数を延長する手順も不要になる。
-/

open Module
universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

/-- 命題C.9 の分離に使う補助補題。有限生成性は本文の有限整数基底から従い、
実部分空間の逆像で割った商の無ねじれ性は補題C.6 の飽和条件から得る。 -/
private theorem exists_dual_of_notMem {M V : Type*} [AddCommGroup M]
    [inst : Module ℤ M] [Module.Finite ℤ M]
    [AddCommGroup V] [Module ℝ V] (f : M →ₗ[ℤ] V) (W : Submodule ℝ V)
    (x : M) (hx : f x ∉ W) :
    ∃ c : Dual ℤ M, c x ≠ 0 ∧ ∀ y, f y ∈ W → c y = 0 := by
  have hi : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst inst
  let N := (W.restrictScalars ℤ).comap f
  have hs : Lattice.Saturated N := by
    intro m hm y hy
    change f (m • y) ∈ W at hy
    rw [map_smul] at hy
    change f y ∈ W
    apply (W.smul_mem_iff (show (m : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hm)).mp
    rwa [Int.cast_smul_eq_zsmul]
  haveI : Module.IsTorsionFree ℤ (M ⧸ N) := (Lattice.saturated_iff N).mp hs
  haveI : Module.Free ℤ (M ⧸ N) := Module.free_of_finite_type_torsion_free'
  have h : N.mkQ x ≠ 0 := fun e => hx ((Submodule.Quotient.mk_eq_zero N).mp e)
  obtain ⟨c, hc⟩ := Projective.exists_dual_ne_zero ℤ h
  refine ⟨c.comp N.mkQ, hc, fun y hy => ?_⟩
  have e : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
  rw [LinearMap.comp_apply, e, map_zero]

variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 命題C.9 の整数周期による検出。本文の整数基底と正定値内積を持つ複体で、
整数コサイクルの調和射影が非零なら、補題C.4 により実微分像の外にある。
その元を分離する汎関数は双対整数複体のサイクルになる。 -/
theorem exists_cycle (z : Closed C n)
    (hz : harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z ≠ 0) :
    ∃ c : Cycle C n, c.val z.val ≠ 0 := by
  classical
  have h : embed C n (G.coord n) z.val ∉ LinearMap.range (G.d (n-1) n) := by
    intro hmem
    apply hz
    apply (harmonicPart_zero_iff_torsion C n _ _ _ (G.basis (n-1)) (G.basis n) z).mpr
    exact (embed_mem_range_iff_torsion C n _ _ (G.basis (n-1)) (G.basis n) z).mp hmem
  haveI := Module.Finite.of_basis (G.basis n)
  obtain ⟨c, hc, hzero⟩ := exists_dual_of_notMem (embed C n (G.coord n))
    (LinearMap.range (G.d (n-1) n)) z.val h
  refine ⟨⟨c, LinearMap.mem_ker.mpr ?_⟩, hc⟩
  apply LinearMap.ext
  intro y
  exact hzero ((C.d (n-1) n).hom y)
    ⟨embed C (n-1) (G.coord (n-1)) y, real_d_embed C (n-1) n _ _ y⟩

end Period

end SHIGURE.IntegerRegulator
