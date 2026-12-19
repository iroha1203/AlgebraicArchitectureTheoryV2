import Formal.SHIGURE.Part5.Arithmetic.MetricTerms
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntegral

/-!
# 定理C.7　標準内積での非零固有値積と格子体積の整数性

## Implementation notes

指定整数基底の正規直交性は `standard_orthonormal` で実現できる。同じ条件を満たす
任意の内積座標で、実微分の η には補題C.4 の整数を、部分格子の体積の二乗には
整数 Gram 行列式を使う。体積自体が整数である必要はない。
-/

universe u
namespace SHIGURE.IntegerRegulator.Metric
open SHIGURE.IntegerRegulator.Lattice

variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)
    (hn : ∀ m, Orthonormal ℝ (fun l => embed C m (G.coord m) (G.basis m l)))

include hn

/-- 定理C.7 の標準内積での比較。本文の正規直交性により、次数 n に入る微分の
η は補題C.4 の gₙ となる。基底添字の等号判定は行列と特性多項式の表示に用いる。 -/
theorem eta_d_eq_modulus [DecidableEq (G.Index (n-1))] [DecidableEq (G.Index n)] :
    eta (G.d (n-1) n) = (modulus (differential C n (G.basis (n-1)) (G.basis n)) : ℝ) :=
  eta_realD_eq_modulus C n _ _ _ _ (hn (n-1)) (hn n)

/-- 定理C.7 の ηₙ の正整数性。指定整数基底の正規直交性から次の次数の g を使う。 -/
theorem exists_nat_energyProduct :
    ∃ k : ℕ, 0 < k ∧ G.energyProduct n = (k : ℝ) := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ eta (G.d (n+1-1) (n+1)) = (k : ℝ) :=
    ⟨_, modulus_pos _, G.eta_d_eq_modulus (n+1) hn⟩
  rw [add_sub_cancel_right] at h
  exact h

/-- 定理C.7 の det'(Δₙ) の正整数性。複体条件で二つの η に分け、
指定整数基底が正規直交であることから両方の因子の正整数性を得る。 -/
theorem exists_nat_lapProduct :
    ∃ k : ℕ, 0 < k ∧ G.lapProduct n = (k : ℝ) := by
  classical
  let g := modulus (differential C n (G.basis (n-1)) (G.basis n))
  obtain ⟨k, hk, he⟩ := G.exists_nat_energyProduct n hn
  refine ⟨g * k, Nat.mul_pos (modulus_pos _) hk, ?_⟩
  calc
    G.lapProduct n = eta (G.d (n-1) n) * G.energyProduct n :=
      spectrumProduct_laplacian _ _ (G.d_comp n)
    _ = ((g * k : ℕ) : ℝ) := by rw [G.eta_d_eq_modulus n hn, he, Nat.cast_mul]

/-- 定理C.7 の gₙ の因子を扱う補題。正規直交な整数基底を整数格子の基底に移し、
その部分格子の体積の二乗を整数 Gram 行列式で計算する。離散性は包含から従う。 -/
private theorem exists_nat_subvolume_sq (M : Submodule ℤ (G.Space n)) [DiscreteTopology M]
    (hm : M ≤ G.lattice n) : ∃ k : ℕ, 0 < k ∧ volume M ^ 2 = (k : ℝ) := by
  let e := LinearEquiv.ofInjective (embed C n (G.coord n)) (embed_injective C n _ (G.basis n))
  exact exists_nat_volume_sq (G.lattice n) ((G.basis n).map e) (hn n) M hm

/-- 定理C.7 の標準内積の場合、飽和した微分像の体積の二乗は正整数。
飽和は整数格子との共通部分なので、正規直交な整数基底で整数座標を持つ。 -/
theorem exists_nat_satVol_sq :
    ∃ k : ℕ, 0 < k ∧ G.satVol n ^ 2 = (k : ℝ) :=
  G.exists_nat_subvolume_sq n hn (G.sat n) inf_le_left

/-- 定理C.7 の標準内積の場合、整数コサイクル格子の体積の二乗は正整数。
閉元は整数格子に属するため、指定した正規直交基底で整数座標を持つ。 -/
theorem exists_nat_volume_cycles_sq :
    ∃ k : ℕ, 0 < k ∧ volume (G.cycles n) ^ 2 = (k : ℝ) :=
  G.exists_nat_subvolume_sq n hn (G.cycles n) inf_le_left

end SHIGURE.IntegerRegulator.Metric
