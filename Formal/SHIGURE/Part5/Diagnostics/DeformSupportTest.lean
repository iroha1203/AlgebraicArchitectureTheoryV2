import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.AddTest

/-!
# 定理16.22　支持条件の肯否

## Implementation notes

同じ単位係数の基底像でも、追加した二辺は始点の支持と元の辺の支持をそれぞれ持つため、可視性の条件は異なる。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]

open Addition Example
open Finsupp (linearCombination single linearCombination_single)

/-- 定理16.22 の検査。始点の基底を新しい辺 c に送ると支持を保つ。 -/
theorem sparse_keeps :
    Keeps sparse.v (support () sparse).e
      (linearCombination ℤ fun _ => single none 1) := by
  apply keeps_of_single _ _ _ (fun _ => none)
  · intro x
    exact (Finsupp.linearCombination_single (R := ℤ) (v := fun _ : loop.V =>
      single (α := (cells (K := loop) ()).E) none (1 : ℤ)) (1 : ℤ) x).trans (one_smul _ _)
  · exact fun _ => Set.Subset.rfl

/-- 定理16.22 の検査。始点の基底を b に送ると支持を保たない。 -/
theorem sparse_fails :
    ¬ Keeps sparse.v (support () sparse).e
      (linearCombination ℤ fun _ => single (some none) 1) := by
  intro h
  apply sparse_pair.2.2.2.1
  refine h () (some none) ?_ (Set.mem_univ _)
  rw [linearCombination_single,one_smul,Finsupp.single_eq_same]
  exact one_ne_zero

end SHIGURE.Diagnostic.Deformation
