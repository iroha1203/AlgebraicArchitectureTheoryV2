import Formal.SHIGURE.Part5.Arithmetic.LatticeProduct
import Formal.SHIGURE.Part5.Arithmetic.LatticePositive

/-!
# 補題C.6　包含から離散性を得た体積公式

## Implementation notes

格子の部分群を同じ実内積空間に置いて体積を測る。全格子の離散性から部分群の離散性が従うので、部分群の入力には包含と飽和性だけが必要となる。
-/

open Module Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- 補題C.6。本文の包含と飽和性から部分格子の離散性、射影像の全格子性と積公式を得る。 -/
theorem projection_formula (h : M ≤ L) (hs : Saturated (M.comap L.subtype)) :
    let W := span ℝ (M : Set E)
    let P := L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
    ∃ _ : DiscreteTopology M, ∃ _ : DiscreteTopology P, IsZLattice ℝ P ∧
      volume L = volume M * volume P := by
  haveI : DiscreteTopology M := DiscreteTopology.of_continuous_injective
    (f := inclusion h) (continuous_subtype_val.subtype_mk _) (inclusion_injective h)
  exact ⟨inferInstance, (projected_full h hs).choose, (projected_full h hs).choose_spec,
    volume_product h hs⟩

omit [IsZLattice ℝ L] in
/-- 補題C.6 の同じ実線形包を持つ部分群は有限指数で、体積比がその指数を与える。
与えた格子自体は周囲の空間全体を張らなくてもよい。 -/
theorem index_formula (h : M ≤ L) (hs : span ℝ (M : Set E) = span ℝ (L : Set E)) :
    ∃ _ : DiscreteTopology M, 0 < M.toAddSubgroup.relIndex L.toAddSubgroup ∧
      volume M = (M.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * volume L := by
  haveI : DiscreteTopology M := DiscreteTopology.of_continuous_injective
    (f := inclusion h) (continuous_subtype_val.subtype_mk _) (inclusion_injective h)
  have e := volume_eq_relIndex_mul h hs
  refine ⟨inferInstance, Nat.pos_of_ne_zero fun he => ?_, e⟩
  have hp := volume_pos M
  rw [e, he, Nat.cast_zero, zero_mul] at hp
  exact lt_irrefl _ hp

end SHIGURE.IntegerRegulator.Lattice
