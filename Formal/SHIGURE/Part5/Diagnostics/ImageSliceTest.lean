import Formal.SHIGURE.Part5.Diagnostics.ImageSliceVisible
import Formal.SHIGURE.Part5.Diagnostics.ImagePointFactor

/-!
# 構成16.5　一点への比較での制限

## Implementation notes

全支持への制限では三角形の三頂点は全て残り、空支持への制限では残らない。一点への比較自身の正方形では、頂点成分の像も一意である。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point
open Triangle

/-- 構成16.5 の支持制限を例16.7 の一点への実際の比較に適用する。 -/
def slice (B : Set PUnit.{1}) :=
  visibleSlice input.mono coarse.mono supports (input.maps_label coarse id rfl label) B

/-- 構成16.5 の支持制限で全体を残すと各頂点は同じ頂点に戻る。 -/
theorem slice_full (a : Fin 3) :
    ∃ x, (slice Set.univ).i.v x = vertex label a :=
  ⟨⟨a,PUnit.unit,⟨Set.mem_univ _,Set.mem_univ _⟩,value_zero _ _⟩,rfl⟩

/-- 構成16.5 の支持制限で空集合を取ると頂点は残らない。 -/
theorem slice_empty (a : Fin 3) :
    ¬ ∃ x, (slice ∅).i.v x = vertex label a := by
  rintro ⟨x,_⟩
  obtain ⟨t,h,_⟩ := x.property
  exact Set.notMem_empty _ h.2

/-- 構成16.5 の成分に対する制限。例16.7 の射影は全ての成分を同じ成分に送る。 -/
theorem slice_center (r : Slice collapse collapse) (u : Component fiber) :
    r.phiMap compatible compatible () u = center := fiber_connected _

/-- 構成16.5 の制限で三角形の恒等比較の辺を全て保ちながら、
粗側を例16.7 の一点に取り替えることはできない。 -/
theorem no_slice : ¬ Nonempty (Slice (CellMap.identity Triangle.cells) collapse) := by
  rintro ⟨r⟩
  exact (r.j.e (0 : Fin 3)).elim

/-- 構成16.5 で辺の写像だけを巡回させると、始点の保存が破れる。 -/
theorem shifted_not_preserves :
    ¬ (⟨id,fun x : Fin 3 => x + 1,id⟩ : Keep Triangle.cells Triangle.cells).Preserves := by
  intro h
  have e : (1 : Fin 3) = 0 := h.s (0 : Fin 3)
  exact (by decide : (1 : Fin 3) ≠ 0) e

/-- 構成16.5 の各側の出現を保っても、細側だけを回転すると恒等比較と可換にならない。 -/
theorem turn_not_commutes :
    let k : Keep Triangle.cells Triangle.cells := ⟨fun x : Fin 3 => x + 1,
      fun x : Fin 3 => x + 1,id⟩
    let j : Keep Triangle.cells Triangle.cells := ⟨id,id,id⟩
    let m := CellMap.identity Triangle.cells
    k.Preserves ∧ j.Preserves ∧ ¬ (Square.mk k j).Commutes m m := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun x => x.elim,fun x => x.elim,fun x => x.elim⟩,
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro h
  exact (by decide : (1 : Fin 3) ≠ 0) (h.v (0 : Fin 3))

end Point

end SHIGURE.Diagnostic.Image
