import Formal.SHIGURE.Part6.RepairObservation.Charts.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Scope.Rank

/-! # The block and stacked ranks in (21.13)

## Implementation notes

For the decision calculation, take the observation block in (21.10)
to have no extra rows. Removing this empty summand by reindexing
lets us use the projection calculation of Theorem 21.12 verbatim.
For the numerical calculation we use the intersection of the two
kernels on the same input space. Neither argument requires independent
rows, independent columns, or any particular ordering of coordinates.
-/

namespace SHIGURE.RepairCharts

open Matrix Module LinearMap

variable {k I N P H : Type*} [Field k] [Fintype N]
  (B : Matrix P N k) (L : Matrix I N k)

/-- The numerical block of (21.13). The additional rows contribute
precisely the dimension of the right hand side on hidden directions. -/
theorem fromRows_rank :
    (fromRows L B).rank = L.rank + finrank k (L.mulVecLin.ker.map B.mulVecLin) := by
  have ker_eq : (fromRows L B).mulVecLin.ker = L.mulVecLin.ker ⊓ B.mulVecLin.ker :=
    Submodule.ext fun v => stack_zero L B v
  have joint : (fromRows L B).rank + finrank k (fromRows L B).mulVecLin.ker =
      finrank k (N → k) := (fromRows L B).mulVecLin.finrank_range_add_finrank_ker
  have known : L.rank + finrank k L.mulVecLin.ker =
      finrank k (N → k) := L.mulVecLin.finrank_range_add_finrank_ker
  rw [ker_eq] at joint
  have restriction := Correction.finrank_image_add_kernel L.mulVecLin.ker B.mulVecLin
  omega

/-- The decision block of (21.13) contains exactly the image of the
known information and the two contributions to the unobserved defect. -/
theorem fromBlocks_rank [Fintype H] (D : Matrix P H k) :
    (fromBlocks D B 0 L).rank = L.rank +
      finrank k ↥(D.mulVecLin.range ⊔ L.mulVecLin.ker.map B.mulVecLin) := by
  let E : Equations k I N P H Empty := ⟨L, 0, B, 0, D, 0⟩
  let e := Equiv.sumEmpty I Empty
  have q : E.Q = L.submatrix e (Equiv.refl N) := by
    ext (i | j) n
    · rfl
    · exact isEmptyElim j
  have block : E.K = (fromBlocks D B 0 L).submatrix
      (Equiv.sumCongr (Equiv.refl P) e) (Equiv.refl (H ⊕ N)) := by
    ext (p | i) (h | n)
    · rfl
    · rfl
    · rfl
    · exact congrFun (congrFun q i) n
  have kernel : E.Q.mulVecLin.ker = L.mulVecLin.ker := by
    apply Submodule.ext
    intro v
    exact (E.Q_zero v).trans ⟨And.left, fun h => ⟨h, funext fun j => isEmptyElim j⟩⟩
  have h := E.K_rank
  rw [block, rank_submatrix, kernel, q, rank_submatrix] at h
  exact h

end SHIGURE.RepairCharts
