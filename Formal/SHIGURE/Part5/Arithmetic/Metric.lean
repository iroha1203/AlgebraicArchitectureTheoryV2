import Formal.SHIGURE.Part5.Arithmetic.IntegralVolume
import Formal.SHIGURE.Part5.Arithmetic.IntegralCycles
import Formal.SHIGURE.Part5.Arithmetic.SpectralLaplacian

/-!
# 定理C.7　全次数の整数基底と内積

## Implementation notes

各次数で別の正定値内積を選べるよう、実係数変更から内積空間への線形同型を用いる。次数移動に備えて、微分は始域と終域の二つの添字で指定する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice

/-- 定理C.7 の本文の選択。整数基底と実内積の表示を同じ整数複体上に指定する。 -/
structure Metric (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) where
  /-- 指定された整数基底の添字。 -/
  Index : ℤ → Type v
  /-- 本文の有限階数条件。 -/
  [finiteIndex : ∀ n, Fintype (Index n)]
  /-- 本文の各項の整数基底。 -/
  basis : ∀ n, Basis (Index n) ℤ (C.X n)
  /-- 各次数で内積を指定する実空間。 -/
  Space : ℤ → Type w
  /-- 実内積からのノルムを持つ加法群。 -/
  [norm : ∀ n, NormedAddCommGroup (Space n)]
  /-- 各項の正定値内積。 -/
  [inner : ∀ n, InnerProductSpace ℝ (Space n)]
  /-- 整数項の実係数変更から内積座標への同型。 -/
  coord : ∀ n, (changeRing C ℝ).X n ≃ₗ[ℝ] Space n

attribute [instance] Metric.finiteIndex Metric.norm Metric.inner

namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (m n : ℤ)

/-- 定理C.7 の実内積空間は拡大した整数基底により有限次元。 -/
instance finiteDimensional : FiniteDimensional ℝ (G.Space n) :=
  Module.Finite.of_basis (((G.basis n).baseChange ℝ).map (G.coord n))

/-- 定理C.7 の実微分。 -/
abbrev d := realD C m n (G.coord m) (G.coord n)

/-- 定理C.7 でラプラシアンに使う二つの微分の合成は零。 -/
theorem d_comp : (G.d n (n+1)).comp (G.d (n-1) n) = 0 :=
  Hodge.differential_comp (changeRing C ℝ) n _ _ _

/-- 定理C.7 の各項の整数格子。 -/
abbrev lattice := integralLattice C n (G.coord n)

/-- 定理C.7 の整数格子の離散性。 -/
instance discrete : DiscreteTopology (G.lattice n) :=
  (integralLattice_full C n (G.coord n) (G.basis n)).choose

/-- 定理C.7 の整数格子は実空間全体を張る。 -/
instance full : IsZLattice ℝ (G.lattice n) :=
  (integralLattice_full C n (G.coord n) (G.basis n)).choose_spec

/-- 定理C.7 の整数微分像は整数格子に含まれるため離散。 -/
instance discreteImage :
    DiscreteTopology ((G.lattice m).map ((G.d m n).restrictScalars ℤ)) :=
  discrete_map_integralLattice C m n (G.coord m) (G.coord n)

end Metric

end SHIGURE.IntegerRegulator
