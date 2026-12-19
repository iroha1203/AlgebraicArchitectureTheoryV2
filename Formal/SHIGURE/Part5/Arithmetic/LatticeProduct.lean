import Formal.SHIGURE.Part5.Arithmetic.LatticeFull
import Formal.SHIGURE.Part5.Arithmetic.LatticeGram

/-!
# 補題C.6　格子体積の積公式

## Implementation notes

延長基底の後半の射影から作った実基底で射影格子の体積を計算する。実基底の張る整数格子と一致することを使うため、一般の生成系に由来する指数を無視せずに済む。
-/

open Module Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]

omit [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] in
/-- 補題C.6。実基底の整数線形包の体積をその基底で測る。 -/
theorem volume_span {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I ℝ E) :
    volume (span ℤ (Set.range b)) = content b := by
  rw [volume_eq_content _ (b.restrictScalars ℤ)]
  simp only [Basis.restrictScalars_apply]

/-- 補題C.6。全格子の体積は飽和部分格子と直交射影像の体積の積。
射影像の離散性は同じ包含と飽和性から得る。 -/
theorem volume_product (h : M ≤ L) (hs : Saturated (M.comap L.subtype)) :
    let W := span ℝ (M : Set E)
    let P := L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
    letI : DiscreteTopology P := (projected_full h hs).choose
    volume L = volume M * volume P := by
  obtain ⟨c, e, hc⟩ := extension_span h hs
  let W := span ℝ (M : Set E)
  let u := fun i => c.ofZLatticeBasis ℝ L (.inl i)
  let v := fun j => c.ofZLatticeBasis ℝ L (.inr j)
  have ec : (fun i => (c i : E)) = Sum.elim u v := by
    funext i
    cases i <;> exact (Basis.ofZLatticeBasis_apply ℝ L c _).symm
  have eu : content u = volume M := by
    simp only [u, Basis.ofZLatticeBasis_apply, e, volume_eq]
  let P := L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
  letI : DiscreteTopology P := (projected_full h hs).choose
  have ev : volume P = content (fun j => Wᗮ.orthogonalProjection (v j)) := by
    have eq : P = span ℤ (Set.range (projectedBasis W (c.ofZLatticeBasis ℝ L) hc)) :=
      projected_eq_span L W c hc
    have aux (N : Submodule ℤ Wᗮ) [DiscreteTopology N]
        (he : N = span ℤ (Set.range (projectedBasis W (c.ofZLatticeBasis ℝ L) hc))) :
        volume N = content (fun j => Wᗮ.orthogonalProjection (v j)) := by
      subst N
      rw [volume_span]
      congr 1
      funext j
      exact projectedBasis_apply _ _ _ j
    exact aux P eq
  change volume L = volume M * volume P
  rw [volume_eq_content L c, ec, content_sum_elim W u v hc, eu, ev]

end SHIGURE.IntegerRegulator.Lattice
