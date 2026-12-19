import Formal.SHIGURE.Part5.Arithmetic.Metric
import Formal.SHIGURE.Part5.Arithmetic.SpectralImage

/-!
# 定理C.7　調和レギュレータと体積

## Implementation notes

各項の体積はすべて選択した内積で測る。調和格子は整数閉元の射影像として取り、実閉元を射影した空間との混同を避ける。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 定理C.7 の整数コサイクル格子。 -/
abbrev cycles := G.lattice n ⊓ (LinearMap.ker (G.d n (n+1))).restrictScalars ℤ

/-- 定理C.7 の飽和した整数微分像。 -/
abbrev sat := saturatedImage C n (G.coord (n-1)) (G.coord n)

/-- 定理C.7 の整数微分像。 -/
abbrev image := (G.lattice (n-1)).map ((G.d (n-1) n).restrictScalars ℤ)

/-- 定理C.7 の整数コサイクル格子の離散性。 -/
instance discreteCycles : DiscreteTopology (G.cycles n) :=
  discrete_of_le (show G.cycles n ≤ G.lattice n from inf_le_left)

/-- 定理C.7 の飽和した整数微分像の離散性。 -/
instance discreteSat : DiscreteTopology (G.sat n) :=
  discrete_of_le (show G.sat n ≤ G.lattice n from inf_le_left)

/-- 定理C.7 の調和格子。 -/
abbrev projected :=
  (G.cycles n).map ((Hodge.harmonic (G.d (n-1) n) (G.d n (n+1))).orthogonalProjection.toLinearMap.restrictScalars ℤ)

/-- 定理C.7 で体積を測る調和格子は調和射影の値域。 -/
theorem projected_eq :
    (G.projected n : Set _) =
      Set.range (harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1))) :=
  harmonicLattice_eq C n _ _ _ (G.basis (n+1))

/-- 定理C.7 の調和格子の全格子性と閉元格子の体積の分解。 -/
theorem projected_full_volume :
    ∃ _ : DiscreteTopology (G.projected n), IsZLattice ℝ (G.projected n) ∧
      volume (G.cycles n) = volume (G.sat n) * volume (G.projected n) :=
  volume_harmonic _ _ (G.d_comp n) (G.lattice (n-1)) (G.lattice n)
    (map_integralLattice_le C (n-1) n _ _)

/-- 定理C.7 の調和格子の離散性。 -/
instance discreteProjected : DiscreteTopology (G.projected n) :=
  (G.projected_full_volume n).choose

/-- 定理C.7 の調和格子の全格子性。 -/
instance fullProjected : IsZLattice ℝ (G.projected n) :=
  (G.projected_full_volume n).choose_spec.1

/-- 定理C.7 の調和レギュレータ R。 -/
abbrev regulator := volume (G.projected n)

/-- 定理C.7 の項の体積 ν。 -/
abbrev covol := volume (G.lattice n)

/-- 定理C.7 の飽和した微分像の体積 b。 -/
abbrev satVol := volume (G.sat n)

/-- 定理C.7 の各次数の η。 -/
abbrev energyProduct := eta (G.d n (n+1))

/-- 定理C.7 のラプラシアンの非零固有値積。 -/
abbrev lapProduct := spectrumProduct (Hodge.laplacian (G.d (n-1) n) (G.d n (n+1)))

end Metric

end SHIGURE.IntegerRegulator
