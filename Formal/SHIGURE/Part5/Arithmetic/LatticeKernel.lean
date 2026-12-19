import Formal.SHIGURE.Part5.Arithmetic.LatticeMeasure
import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated

/-!
# 定理C.7　整数核の実線形包

## Implementation notes

整数コサイクルの格子を周囲の実空間内の部分加群として保つため、整数核を全格子と
実核の共通部分で表す。核の実基底を先に選ぶと整数格子に属する保証がないので、
整数と実数の階数定理を比較する。整数像の離散性により、像の整数階数がその
実線形包の次元に一致する。
-/

open Module Submodule
namespace SHIGURE.IntegerRegulator.Lattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- 定理C.7 で補題C.6 を整数コサイクルに適用するための補題。
本文の実係数化した微分 `a` と始域の全格子 `L` を取る。整数像の離散性は
微分が終域の整数格子に値を取ることから得られ、整数核の離散性は包含から従う。 -/
theorem span_kernel (a : E →ₗ[ℝ] F) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (L.map (a.restrictScalars ℤ))] :
    span ℝ (↑(L ⊓ (LinearMap.ker a).restrictScalars ℤ) : Set E) = LinearMap.ker a := by
  haveI : DiscreteTopology ↥(L ⊓ (LinearMap.ker a).restrictScalars ℤ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp
      ((SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L)).mono
        fun _ hx => hx.1)
  have him : span ℝ (↑(L.map (a.restrictScalars ℤ)) : Set F) = LinearMap.range a := by
    change span ℝ (a '' (L : Set E)) = LinearMap.range a
    rw [← map_span, IsZLattice.span_top, Submodule.map_top]
  apply Submodule.eq_of_le_of_finrank_eq (span_le.mpr fun _ hx => hx.2)
  let f := (a.restrictScalars ℤ).domRestrict L
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, ← L.finrank_map_subtype_eq (LinearMap.ker f),
    ZLattice.rank ℝ L] at h
  dsimp only [f] at h
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, LinearMap.ker_restrictScalars,
    map_comap_subtype, finrank_eq_finrank_span, him, finrank_eq_finrank_span] at h
  exact Nat.add_left_cancel (h.trans a.finrank_range_add_finrank_ker.symm)

end SHIGURE.IntegerRegulator.Lattice
