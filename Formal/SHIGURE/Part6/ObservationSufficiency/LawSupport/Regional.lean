import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Vertices
import Formal.SHIGURE.Part5.Diagnostics.GlueArea

/-!
# 例20.15　同一の原始比較から作る二領域

## Implementation notes

定理16.24 の領域に唯一のラベルの値集合を全体として渡す。単一の
領域を選ぶと定理20.14 の可視グラフがそのまま得られる。交差は別に
定理16.24 の paired support から取るので、領域の点が一致する必要はない。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
variable (k : ℕ)

/-- 例20.15 の細かい側の支持とラベル条件。定理20.14 の閉路側を使用する。 -/
def fineArea : Area (cells k true) (Source k) Unit :=
  ⟨(system k true).left, (system k true).left_mono, fun _ => Set.univ⟩

/-- 例20.15 の粗い側の支持とラベル条件。 -/
def coarseArea : Area point (C k) Unit :=
  ⟨(system k true).right, (system k true).right_mono, fun _ => Set.univ⟩

/-- 定理16.24 の比較のラベル条件が成立。 -/
theorem maps_values (l : Unit) :
    Set.MapsTo (read k) ((fineArea k).values l) ((coarseArea k).values l) :=
  fun _ _ => Set.mem_univ _

/-- 例20.15 の A を細かい側に引き戻す。 -/
abbrev leftFiber := read k ⁻¹' leftSet k

/-- 例20.15 の B を細かい側に引き戻す。 -/
abbrev rightFiber := read k ⁻¹' rightSet k

/-- 例20.15 の細かい側でも二領域は全支持を覆う。 -/
theorem fiber_covers : leftFiber k ∪ rightFiber k = Set.univ := by
  rw [leftFiber, rightFiber, ← Set.preimage_union, covers, Set.preimage_univ]

/-- 例20.15 の細かい側の実セル交差。 -/
abbrev fineMeet := (fineArea k).meet (leftFiber k) (rightFiber k)

/-- 例20.15 の粗い側の実セル交差。 -/
abbrev coarseMeet := (coarseArea k).meet (leftSet k) (rightSet k)

/-- 例20.15 の細かい側の単独の領域は定理20.14 の可視グラフに一致。 -/
theorem fine_part (A : Set (C k)) :
    ((fineArea k).part (read k ⁻¹' A)).cells () = fine true A := by
  rw [Area.cells_part]
  change (system k true).left.visible _ (Set.univ ∩ (read k ⁻¹' A)) = _
  rw [Set.univ_inter]

/-- 例20.15 の粗い側でも同様に定理20.14 の可視セル系を使える。 -/
theorem coarse_part (A : Set (C k)) :
    ((coarseArea k).part A).cells () = coarse A := by
  rw [Area.cells_part]
  change (system k true).right.visible _ (Set.univ ∩ A) = _
  rw [Set.univ_inter]
  rfl

end SHIGURE.LawSupport.Cycle
