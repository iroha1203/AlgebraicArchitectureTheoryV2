import Formal.SHIGURE.Part5.Diagnostics.DivideSupport
import Formal.SHIGURE.Part5.Diagnostics.CellExample
import Formal.SHIGURE.Part5.Diagnostics.CellDual

/-!
# 定理16.22　重複出現と空の出現集合

## Implementation notes

一頂点一辺という同じ入力で、面に辺が三度出現する場合と一度も出現しない場合を区別する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

open Example
open Finsupp (single)

/-- 定理16.22 の一面に同じループが三度現れるときの出現。 -/
def triple (i : Fin 3) : Occ (K := loop) () :=
  ⟨((),i),by match i with | 0 | 1 | 2 => rfl⟩

/-- 定理16.22 の同じ面の三つの出現は異なる辺になる。 -/
theorem triple_injective :
    Function.Injective (fun i => link (K := loop) () () i) := by
  intro i j h
  dsimp only at h
  rw [link_of_eq (K := loop) () () i (triple i).property,
    link_of_eq (K := loop) () () j (triple j).property] at h
  exact congrArg (fun o : Occ (K := loop) () => o.val.2) (Sum.inr.inj h)

/-- 定理16.22 の各出現の追加面について実際の三辺の微分を計算する。 -/
theorem triple_boundary (Λ : Type*) [CommRing Λ] (i : Fin 3) :
    let D := cells (K := loop) ()
    D.boundary2 Λ (single (.inr (triple i)) 1) =
      single (α := D.E) none 1 - single (α := D.E) (some (some (.inr (triple i)))) 1 +
        single (α := D.E) (some none) 1 := by
  intro D
  rw [Cells.boundary2_single]
  rfl

/-- 定理16.22 の面に接しないループ。 -/
def bare : Cells where
  V := Unit
  E := Unit
  F := Empty
  s := id
  t := id
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 x := Empty.elim x
  v1 x := Empty.elim x
  v2 x := Empty.elim x

/-- 定理16.22 の空の場合。追加面も中心面もない。 -/
theorem bare_empty :
    IsEmpty (Occ (K := bare) ()) ∧ IsEmpty (cells (K := bare) ()).F :=
  ⟨⟨fun o => Empty.elim o.val.1⟩,⟨fun f => Sum.elim Empty.elim (fun o : Occ (K := bare) () => Empty.elim o.val.1) f⟩⟩

end Division

end SHIGURE.Diagnostic.Deformation
