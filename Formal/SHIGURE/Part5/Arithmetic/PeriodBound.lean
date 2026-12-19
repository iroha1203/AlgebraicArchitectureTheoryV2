import Formal.SHIGURE.Part5.Arithmetic.PeriodSeparate
import Formal.SHIGURE.Part5.Arithmetic.PeriodBasis
import Formal.SHIGURE.Part5.Arithmetic.PeriodHarmonic

/-!
# 命題C.9　整数周期の量的分離

## Implementation notes

本文の最大値は有限非空の添字上だけで定義する。自由部分が零のときは添字が空なので、整数周期の分離から直接すべての調和成分が消える。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

open TensorProduct
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

variable {ι : Type*} (c : ι → Cycle C n)

/-- 命題C.9 の L。各双対サイクルを実数に延長した後、指定内積での作用素ノルムの最大値を取る。 -/
def maxNorm [Fintype ι] [Nonempty ι] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ‖form G n (c i)‖

/-- 命題C.9 で各基底サイクルの双対ノルムは L 以下。 -/
theorem norm_le_maxNorm [Fintype ι] [Nonempty ι] (i : ι) :
    ‖form G n (c i)‖ ≤ maxNorm G n c :=
  Finset.le_sup' (fun j => ‖form G n (c j)‖) (Finset.mem_univ i)

variable (b : Basis ι ℤ (FreePart C n)) (hb : ∀ i, freeClass C n (c i) = b i)

include hb

/-- 命題C.9（β 正）。本文の任意の基底とその代表に対し、整数コサイクルの調和成分は
零であるか、ノルムが L の逆数以上。基底と代表の存在は exists_cycle_basis。 -/
theorem separation [Fintype ι] [Nonempty ι] (z : Closed C n) :
    harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z = 0 ∨
    (maxNorm G n c)⁻¹ ≤ ‖harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z‖ := by
  refine or_iff_not_imp_left.mpr fun hz => ?_
  obtain ⟨i,hi⟩ := exists_basis_period C n c b hb z (exists_cycle G n z hz)
  have h := (one_le_norm_mul G n (c i) z hi).trans
    (mul_le_mul_of_nonneg_right (norm_le_maxNorm G n c i) (norm_nonneg _))
  have hp := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h) (norm_nonneg _)
  apply (inv_le_iff_one_le_mul₀ hp).mpr
  rwa [mul_comm]

/-- 命題C.9（β 零）。空基底のときは非零周期を持つ基底代表がない。 -/
theorem vanished [IsEmpty ι] (z : Closed C n) :
    harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z = 0 := by
  by_contra hz
  obtain ⟨i,_⟩ := exists_basis_period C n c b hb z (exists_cycle G n z hz)
  exact isEmptyElim i

end Period

end SHIGURE.IntegerRegulator
