import Formal.SHIGURE.Part5.Arithmetic.LatticeProject

/-!
# 補題C.6　直交射影像の整数生成元

## Implementation notes

射影の実線形性から得られる整数線形写像で格子の像を取る。
実線形包の等式だけでは格子の指数を区別できないため、延長基底が整数上で
生成するという `Basis.ofZLatticeBasis_span` を使い、両方向の包含を整数上で示す。
-/

open Module Submodule
open scoped InnerProductSpace
namespace SHIGURE.IntegerRegulator.Lattice

/-- 補題C.6 の直交射影像を `projectedBasis` の整数線形包と同定する補題。
本文の全格子 `L` の離散性と実生成性を使う。`c` は証明中の延長整数基底で、
`h` はその前半が部分格子の実線形包 `W` を生成するという条件。 -/
theorem projected_eq_span {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (W : Submodule ℝ E) (c : Basis (I ⊕ J) ℤ L)
    (h : span ℝ (Set.range (fun i => c.ofZLatticeBasis ℝ L (.inl i))) = W) :
    L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ) =
      span ℤ (Set.range (projectedBasis W (c.ofZLatticeBasis ℝ L) h)) := by
  let b := c.ofZLatticeBasis ℝ L
  let p := Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ
  calc
    L.map p = (span ℤ (Set.range b)).map p :=
      congrArg (Submodule.map p) (c.ofZLatticeBasis_span ℝ L).symm
    _ = span ℤ (Set.range (p ∘ b)) := by rw [map_span, Set.range_comp]
    _ = span ℤ (Set.range (projectedBasis W b h)) := by
      refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
      · rintro _ ⟨i | j, rfl⟩
        · have hi : b (.inl i) ∈ W := by
            rw [← h]
            exact subset_span ⟨i, rfl⟩
          have hz : (p ∘ b) (.inl i) = 0 := orthogonalProjection_orthogonal_apply_eq_zero hi
          rw [hz]
          exact zero_mem _
        · exact subset_span ⟨j, projectedBasis_apply W b h j⟩
      · rintro _ ⟨j, rfl⟩
        exact ⟨.inr j, (projectedBasis_apply W b h j).symm⟩

end SHIGURE.IntegerRegulator.Lattice
