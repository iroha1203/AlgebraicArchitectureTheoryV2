import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Parts
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Biproduct
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Intersection

/-!
# 例20.15　粗い側と細かい側の零次差制限

## Implementation notes

定理16.24 の差制限を局所零次の直和の座標と交差の座標で挟む。
両領域とも局所座標は定数関数である。細かい側の二点で同じ差が
現れることは、実セル交差での定数関数の評価から従う。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の粗い側の零次差制限。 -/
abbrev rCoarse := ((coarseArea k).toMeet Λ (leftSet k) (rightSet k) 0).hom

/-- 例20.15 の細かい側の零次差制限。 -/
abbrev rFine := ((fineArea k).toMeet Λ (leftFiber k) (rightFiber k) 0).hom

/-- 例20.15 の粗い側の二つの局所座標。 -/
def localPoint := localCoord (coarseArea k) Λ (leftSet k) (rightSet k)
  (point_left k Λ) (point_right k Λ)

/-- 例20.15 の細かい側の二つの局所座標。 -/
def localPair := localCoord (fineArea k) Λ (leftFiber k) (rightFiber k)
  (left_constants k Λ) (right_constants k Λ)

/-- 例20.15 の粗い実セル交差の一点座標。 -/
def pointCoord := regionCoord (coarseMeet k) Λ (point_meet k Λ)

/-- 例20.15 の粗い側の零次差制限の座標式。 -/
theorem coarse_difference (x y : Λ) :
    rCoarse k Λ (localPoint k Λ (x, y)) = pointCoord k Λ (x - y) :=
  local_difference (coarseArea k) Λ _ _ (point_left k Λ) (point_right k Λ) x y

/-- 例20.15 の細かい側の零次差制限の座標式。 -/
theorem fine_difference (x y : Λ) :
    meetCoord k Λ (rFine k Λ (localPair k Λ (x, y))) = (x - y, x - y) := by
  have h := local_difference (fineArea k) Λ _ _ (left_constants k Λ)
    (right_constants k Λ) x y
  exact (congrArg (meetCoord k Λ) h).trans (meetCoord_constant k Λ _)

/-- 例20.15 の粗い側の差制限は全射。 -/
theorem rCoarse_surjective : Function.Surjective (rCoarse k Λ) := by
  intro z
  obtain ⟨x, rfl⟩ := (pointCoord k Λ).surjective z
  refine ⟨localPoint k Λ (x, 0), ?_⟩
  rw [coarse_difference, sub_zero]

end
end SHIGURE.LawSupport.Cycle
