import Formal.SHIGURE.Part5.Arithmetic.LatticeMeasure

/-!
# 補題C.6 の格子体積の正値性と定理C.7 の規格化

## Implementation notes

離散な整数部分加群の整数基底について、その実階数と整数階数を比較する。
これにより周囲空間を実線形包に取り替えずに、部分格子にも全格子にも同じ
Gram 行列による体積計算を適用できる。
-/

open Module Matrix Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {I : Type*} [Fintype I]

/-- 補題C.6 の部分格子の体積計算に用いる実線形独立性。
本文の離散性により、整数基底の張る実部分空間の次元が整数階数に一致する。 -/
theorem linearIndependent_basis (b : Basis I ℤ L) :
    LinearIndependent ℝ (fun i => (b i : E)) := by
  have hs : span ℤ (Set.range (L.subtype ∘ b)) = L := by
    rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
  have hd : DiscreteTopology (span ℤ (Set.range (L.subtype ∘ b))) := hs.symm ▸ inferInstance
  change LinearIndependent ℝ (L.subtype ∘ b)
  rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete hd,
    Set.finrank, hs, finrank_eq_card_basis b]

/-- 補題C.6 の格子体積は正。本文の有限次元実内積空間における格子の離散性から
実線形独立性を得るので、全格子性を必要としない。 -/
theorem volume_pos : 0 < volume L := by
  rw [volume_eq]
  exact content_pos _ (linearIndependent_basis L (finBasis ℤ L))

omit [FiniteDimensional ℝ E] in
/-- 定理C.7 で指定した内積に関する正規直交性から、基底体積が 1 と分かる。 -/
theorem content_eq_one [DecidableEq I] (v : I → E) (h : Orthonormal ℝ v) :
    content v = 1 := by
  have hg : gram ℝ v = 1 := by
    ext i j
    rw [gram_apply, one_apply, orthonormal_iff_ite.mp h]
  rw [content_eq, hg, det_one, Real.sqrt_one]

/-- 定理C.7 の規格化。本文の指定整数基底が正規直交となる内積を用いると、
整数基底による体積計算から格子体積が 1 となる。 -/
theorem volume_eq_one (b : Basis I ℤ L) (h : Orthonormal ℝ (fun i => (b i : E))) :
    volume L = 1 := by
  classical
  rw [volume_eq_content L b]
  exact content_eq_one _ h

end SHIGURE.IntegerRegulator.Lattice
