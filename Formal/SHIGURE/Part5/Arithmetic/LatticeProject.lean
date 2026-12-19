import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-!
# 補題C.6　延長基底を直交補へ射影した実基底

## Implementation notes

補題C.6 の証明で延長した整数基底を実数上で考え、前半と後半の添字を直和で表す。
直交補に別の正規直交基底を選ぶと射影前の格子生成元との対応が失われるため、
後半の添字を保ったまま Mathlib の `Basis.mk` で射影像を基底にする。
添字の有限性は有限次元空間の基底から従う。
-/

open Module Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I J : Type*} (W : Submodule ℝ E) (b : Basis (I ⊕ J) ℝ E)
    (h : span ℝ (Set.range (fun i => b (.inl i))) = W)

/-- 補題C.6 の直交射影像の全格子性を示すための実基底。
有限次元実内積空間は本文の周囲空間で、`b` は延長基底、`h` は部分格子の実線形包の表示。 -/
def projectedBasis : Basis J ℝ Wᗮ := by
  let p := Wᗮ.orthogonalProjection.toLinearMap
  have hk : LinearMap.ker p = W :=
    (ker_orthogonalProjection (K := Wᗮ)).trans W.orthogonal_orthogonal
  have hd := (linearIndependent_sum.mp b.linearIndependent).2
  refine Basis.mk (hd.1.map (f := p) ?_) ?_
  · rw [hk, ← h]
    exact hd.2.symm
  · let S := span ℝ (Set.range (p ∘ b ∘ Sum.inr))
    have hs : span ℝ (Set.range b) ≤ S.comap p := by
      apply span_le.mpr
      rintro _ ⟨i | j, rfl⟩
      · have hi : b (.inl i) ∈ LinearMap.ker p := by
          rw [hk, ← h]
          exact subset_span ⟨i, rfl⟩
        change p (b (.inl i)) ∈ S
        rw [LinearMap.mem_ker.mp hi]
        exact S.zero_mem
      · exact subset_span ⟨j, rfl⟩
    rw [b.span_eq] at hs
    intro y _
    have hy : Wᗮ.orthogonalProjection y ∈ S := hs (mem_top (x := (y : E)))
    rwa [orthogonalProjection_mem_subspace_eq_self] at hy

/-- 補題C.6 の `projectedBasis` と直交射影の対応。
同じ延長基底と実線形包の表示の下で、格子生成元の像を後半の添字で読み出す。 -/
theorem projectedBasis_apply (j : J) :
    projectedBasis W b h j = Wᗮ.orthogonalProjection (b (.inr j)) := by
  unfold projectedBasis
  exact Basis.mk_apply _ _ j

end SHIGURE.IntegerRegulator.Lattice
