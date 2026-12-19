import Formal.SHIGURE.Part5.Diagnostics.DeformRename
import Formal.SHIGURE.Part5.Diagnostics.AddTest

/-!
# 定理16.22　同じ三辺でも支持が異なる例

## Implementation notes

端点と三辺だけを照合すると区別できない二つの表を比較する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}

open Example Addition

/-- 定理16.22 の同じ支持での恒等復元。重複した三辺の位置を保つ。 -/
theorem sparse_same (i : Fin 3) :
    (Rename.refl sparse).e (side loop () i) =
      side loop ((Rename.refl sparse).f ()) i :=
  (Rename.refl sparse).side_eq () i

/-- 定理16.22 のループで支持を全支持に置き換えると同型は存在しない。 -/
theorem sparse_ne_full :
    IsEmpty (Rename sparse (Support.generated loop (fun _ => Set.univ))) := by
  constructor
  intro m
  have h : () ∈ sparse.e () := by
    rw [m.edge]
    exact ⟨Set.mem_univ _,Set.mem_univ _⟩
  exact h

end SHIGURE.Diagnostic.Deformation
