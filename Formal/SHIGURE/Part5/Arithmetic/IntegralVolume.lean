import Formal.SHIGURE.Part5.Arithmetic.IntegralQuotient
import Formal.SHIGURE.Part5.Arithmetic.LatticeHarmonic

/-!
# 定理C.7　飽和微分像とねじれ群の位数

## Implementation notes

微分像と飽和微分像の実線形包を同定し、補題C.6 の指数公式を同じ内積で適用する。指数が零でないことを両格子の体積の正値性から導き、ねじれ群の有限性を別途仮定しない。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {I J : Type*} [Fintype I] [Fintype J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    {K : Type*} (c : Basis K ℤ (C.X (n+1)))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
include k a b c in
/-- 定理C.7 の整数微分像の体積は飽和した微分像の体積の t 倍。
両項の格子条件は整数基底を用いた integralLattice_full から得られる。 -/
theorem volume_image_eq_torsionOrder_mul
    [DiscreteTopology (integralLattice C (n-1) i)] [IsZLattice ℝ (integralLattice C (n-1) i)]
    [DiscreteTopology (integralLattice C n j)] :
    letI := discrete_map_integralLattice C (n-1) n i j
    letI := discrete_of_le (show saturatedImage C n i j ≤ integralLattice C n j from inf_le_left)
    volume ((integralLattice C (n-1) i).map ((realD C (n-1) n i j).restrictScalars ℤ)) =
      (torsionOrder C n : ℝ) * volume (saturatedImage C n i j) := by
  letI := discrete_map_integralLattice C (n-1) n i j
  letI := discrete_of_le (show saturatedImage C n i j ≤ integralLattice C n j from inf_le_left)
  rw [← index_eq_torsionOrder C n i j k a b c]
  apply volume_eq_relIndex_mul (image_le_saturatedImage C n i j)
  rw [saturatedImage, span_sat _ _ _ (map_integralLattice_le C (n-1) n i j)]
  change Submodule.span ℝ ((realD C (n-1) n i j) '' (integralLattice C (n-1) i : Set U)) = _
  rw [← Submodule.map_span, IsZLattice.span_top, Submodule.map_top]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
include i j k a b c in
/-- 定理C.7 の t は正の整数。有限整数基底から全格子の条件を得る。 -/
theorem torsionOrder_pos : 0 < torsionOrder C n := by
  obtain ⟨hd, hf⟩ := integralLattice_full C (n-1) i a
  obtain ⟨hd', _⟩ := integralLattice_full C n j b
  letI := discrete_map_integralLattice C (n-1) n i j
  have h := volume_pos ((integralLattice C (n-1) i).map ((realD C (n-1) n i j).restrictScalars ℤ))
  rw [volume_image_eq_torsionOrder_mul C n i j k a b c] at h
  exact Nat.pos_of_ne_zero fun ht => by simp [ht] at h

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
include i j k a b c in
/-- 定理C.7 の整数ねじれ群の有限性。有限基底から位数の正値性を使う。 -/
theorem finite_torsion : Finite (Submodule.torsion ℤ (C.homology n)) :=
  Nat.finite_of_card_ne_zero (torsionOrder_pos C n i j k a b c).ne'

end SHIGURE.IntegerRegulator
