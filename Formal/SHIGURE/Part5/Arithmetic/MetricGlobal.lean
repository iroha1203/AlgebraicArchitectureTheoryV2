import Formal.SHIGURE.Part5.Arithmetic.MetricLocal
import Formal.SHIGURE.Part5.Arithmetic.MetricOutside
import Formal.SHIGURE.Part5.Arithmetic.Alternating
import Formal.SHIGURE.Part5.Arithmetic.AlternatingVolume

/-!
# 定理C.7　有界複体の交互積

## Implementation notes

支持の始点 r を任意の整数に取り、全指数をそこからの相対次数で書く。次数移動に伴う符号の選択に依存する新しい複体を作らず、同じ複体の微分と格子に直接適用できる。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

open Finset

/-- 定理C.7 の次数移動版。本文の有界性を区間 [r,r+m] の直前と直後が零という
必要な部分だけに限定し、相対次数を用いて交互積を計算する。 -/
theorem product_shift (r : ℤ) (m : ℕ)
    [Subsingleton (C.X (r-1))] [Subsingleton (C.X (r + m + 1))] :
    (∏ n ∈ range (m+1), G.lapProduct (r+n) ^ ((-1 : ℤ) ^ (n+1) * (n : ℤ))) =
    (∏ n ∈ range (m+1), G.regulator (r+n) ^ (2 * (-1 : ℤ) ^ n)) *
      (∏ n ∈ range m, (torsionOrder C (r+n+1) : ℝ) ^ (2 * (-1 : ℤ) ^ n)) *
      (∏ n ∈ range (m+1), G.covol (r+n) ^ (2 * (-1 : ℤ) ^ (n+1))) := by
  have ht : G.energyProduct (r+m) = 1 := by
    haveI := G.space_subsingleton (r+m+1)
    rw [energyProduct, show G.d (r+m) (r+m+1) = 0 from Subsingleton.elim _ _, eta_zero]
  refine (alternating_laplacian m (fun n => G.lapProduct (r+n))
    (fun n => G.energyProduct (r+n)) (fun _ => eta_pos _) ht ?_).trans ?_
  · intro n _
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, lapProduct_eq, add_sub_cancel_right]
  · have h := alternating_volume m (fun n => G.energyProduct (r+n))
        (fun n => torsionOrder C (r+n)) (fun n => G.satVol (r+n))
        (fun n => G.regulator (r+n)) (fun n => G.covol (r+n))
        (fun _ _ => volume_pos _) (by simp [G.satVol_eq_one_of_prev r])
        (by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using G.satVol_eq_one (r+m+1))
        (by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
          congrArg (fun x : ℕ => (x : ℝ)) (G.torsionOrder_eq_one (r+m+1)))
        (fun n _ => by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
          G.energyProduct_eq (r+n))
    simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using h

/-- 定理C.7 の交互積。負次数と m より大きい次数での消滅を本文通りに仮定する。 -/
theorem product (m : ℕ) (h : ∀ n : ℤ, n < 0 ∨ (m : ℤ) < n → Subsingleton (C.X n)) :
    (∏ n ∈ range (m+1), G.lapProduct n ^ ((-1 : ℤ) ^ (n+1) * (n : ℤ))) =
    (∏ n ∈ range (m+1), G.regulator n ^ (2 * (-1 : ℤ) ^ n)) *
      (∏ n ∈ range m, (torsionOrder C (n+1) : ℝ) ^ (2 * (-1 : ℤ) ^ n)) *
      (∏ n ∈ range (m+1), G.covol n ^ (2 * (-1 : ℤ) ^ (n+1))) := by
  haveI := h (0-1) (by omega)
  haveI := h (0+m+1) (by omega)
  simpa only [zero_add] using G.product_shift 0 m

end Metric

end SHIGURE.IntegerRegulator
