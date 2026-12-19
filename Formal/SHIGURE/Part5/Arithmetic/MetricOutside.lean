import Formal.SHIGURE.Part5.Arithmetic.MetricTerms

/-!
# 定理C.7　次数範囲の外での体積と非零固有値積

## Implementation notes

零項を含む複体で、各量の定義から空積と零次元体積の規約を導く。
飽和微分像とねじれについては、直前の微分が零であることだけを使う。
これにより最初の項が零でない場合にも同じ計算を適用できる。
-/

open Module
universe u
namespace SHIGURE.IntegerRegulator.Metric
open Lattice

variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 定理C.7 の範囲外の零項は、実係数変更と内積座標への同型を通しても零になる。 -/
theorem space_subsingleton [Subsingleton (C.X n)] : Subsingleton (G.Space n) := by
  haveI : Subsingleton ((changeRing C ℝ).X n) := by
    change Subsingleton (TensorProduct ℤ ℝ (C.X n))
    infer_instance
  exact (G.coord n).symm.injective.subsingleton

/-- 定理C.7 の飽和像の計算。直前の微分が零なら実微分像との共通部分は零格子。 -/
private theorem sat_eq_bot_of_d_eq_zero (hd : G.d (n-1) n = 0) : G.sat n = ⊥ := by
  change G.lattice n ⊓ (LinearMap.range (G.d (n-1) n)).restrictScalars ℤ = ⊥
  rw [hd, LinearMap.range_zero, Submodule.restrictScalars_bot, inf_bot_eq]

/-- 定理C.7 のねじれ群の位数の計算。直前の微分が零なら整数像と飽和像が
ともに零になるため、`index_eq_torsionOrder` の指数は 1 になる。 -/
private theorem torsionOrder_eq_one_of_d_eq_zero (hd : G.d (n-1) n = 0) :
    torsionOrder C n = 1 := by
  have hs := G.sat_eq_bot_of_d_eq_zero n hd
  have hi : G.image n ≤ G.sat n := image_le_saturatedImage C n _ _
  have he : G.image n = G.sat n := le_antisymm hi (hs.trans_le bot_le)
  rw [← index_eq_torsionOrder C n (G.coord (n-1)) (G.coord n) (G.coord (n+1))
    (G.basis (n-1)) (G.basis n) (G.basis (n+1))]
  change (G.image n).toAddSubgroup.relIndex (G.sat n).toAddSubgroup = 1
  rw [he, AddSubgroup.relIndex_self]

section Outside
variable [Subsingleton (C.X n)]

/-- 定理C.7 の範囲外では整数格子が零次元なので ν は 1。 -/
theorem covol_eq_one : G.covol n = 1 := by
  haveI := G.space_subsingleton n
  exact volume_zero (G.lattice n)

/-- 定理C.7 の範囲外では飽和微分像が零次元なので b は 1。 -/
theorem satVol_eq_one : G.satVol n = 1 := by
  haveI := G.space_subsingleton n
  exact volume_zero (G.sat n)

/-- 定理C.7 の範囲外では調和空間が零次元なので調和レギュレータは 1。 -/
theorem regulator_eq_one : G.regulator n = 1 := by
  haveI := G.space_subsingleton n
  exact volume_zero (G.projected n)

/-- 定理C.7 の範囲外では始域が零なので η は空積。 -/
theorem energyProduct_eq_one : G.energyProduct n = 1 := by
  haveI := G.space_subsingleton n
  rw [energyProduct, show G.d n (n+1) = 0 from Subsingleton.elim _ _, eta_zero]

include G in
/-- 定理C.7 の範囲外では直前の微分の終域が零なのでねじれ群の位数は 1。 -/
theorem torsionOrder_eq_one : torsionOrder C n = 1 := by
  haveI := G.space_subsingleton n
  exact G.torsionOrder_eq_one_of_d_eq_zero n (Subsingleton.elim _ _)

/-- 定理C.7 の範囲外では二つの隣接微分がともに零なので、ラプラシアンの非零固有値積は 1。 -/
theorem lapProduct_eq_one : G.lapProduct n = 1 := by
  haveI := G.space_subsingleton n
  rw [lapProduct, spectrumProduct_laplacian _ _ (G.d_comp n),
    show G.d (n-1) n = 0 from Subsingleton.elim _ _,
    show G.d n (n+1) = 0 from Subsingleton.elim _ _, eta_zero, eta_zero, one_mul]

end Outside

variable [Subsingleton (C.X (n-1))]

/-- 定理C.7 の初項では直前の項が零なので、飽和微分像の体積は 1。 -/
theorem satVol_eq_one_of_prev : G.satVol n = 1 := by
  haveI := G.space_subsingleton (n-1)
  haveI : Subsingleton (G.sat n) := Submodule.subsingleton_iff_eq_bot.mpr
    (G.sat_eq_bot_of_d_eq_zero n (Subsingleton.elim _ _))
  exact volume_zero (G.sat n)

include G in
/-- 定理C.7 の初項でねじれ群の位数は 1。直前の項が零という本文の仮定を用いる。 -/
theorem torsionOrder_eq_one_of_prev : torsionOrder C n = 1 := by
  haveI := G.space_subsingleton (n-1)
  exact G.torsionOrder_eq_one_of_d_eq_zero n (Subsingleton.elim _ _)

end SHIGURE.IntegerRegulator.Metric
