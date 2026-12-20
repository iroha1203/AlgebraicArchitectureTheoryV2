import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Overlap
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Closed
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coordinates

/-!
# 例20.15　局所零次の計算

## Implementation notes

細かい側では定理20.14 の可視グラフへ戻り、第一領域の三頂点と第二領域での
帰納法の計算を利用する。粗い側の一点性は支持が非空の領域一般に対して示す。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
universe r
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の細かい側の A において、定数関数が閉元の全て。 -/
theorem left_constants :
    Function.Bijective (constantVertex (((fineArea k).part (leftFiber k)).cells ()) Λ) := by
  rw [leftFiber, fine_part]
  exact constant_bijective Λ _ (center k true) left_connected

/-- 例20.15 の細かい側の B において、定数関数が閉元の全て。 -/
theorem right_constants :
    Function.Bijective (constantVertex (((fineArea k).part (rightFiber k)).cells ()) Λ) := by
  rw [rightFiber, fine_part]
  exact constant_bijective Λ _ (rightW 0) right_connected

/-- 例20.15 の粗い側では非空の任意の領域で定数関数が閉元の全て。 -/
theorem point_constants (A : Set (C k)) (h : A.Nonempty) :
    Function.Bijective (constantVertex (((coarseArea k).part A).cells ()) Λ) := by
  rw [coarse_part]
  obtain ⟨i, hi⟩ := h
  exact constant_bijective Λ _ (⟨(), i, Set.mem_univ _, hi⟩ : (coarse A).V)
    fun x _ p => congrArg x (Subtype.ext (@Subsingleton.elim Unit _ p.val _))

/-- 例20.15 の粗い側の単独の第一領域の定数座標。 -/
theorem point_left :
    Function.Bijective (constantVertex (((coarseArea k).part (leftSet k)).cells ()) Λ) :=
  point_constants k Λ _ ⟨0, rfl⟩

/-- 例20.15 の粗い側の単独の第二領域の定数座標。 -/
theorem point_right :
    Function.Bijective (constantVertex (((coarseArea k).part (rightSet k)).cells ()) Λ) :=
  point_constants k Λ _ ⟨-1, pred_ne k⟩

/-- 例20.15 の粗い側の実セル交差の定数座標。 -/
theorem point_meet :
    Function.Bijective (constantVertex ((coarseMeet k).cells ()) Λ) :=
  constant_bijective Λ _ (meetPoint k) fun x _ p => congrArg x (meet_unique k p)

end SHIGURE.LawSupport.Cycle
