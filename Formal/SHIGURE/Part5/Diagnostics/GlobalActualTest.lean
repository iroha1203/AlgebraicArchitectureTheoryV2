import Formal.SHIGURE.Part5.Diagnostics.GlobalComponent
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonExample

/-!
# 定理16.25　二被覆の恒等比較での判定

## Implementation notes

第3章の二被覆で片方の領域が空でも、定理16.25 の交差の両条件を命題16.2 の実際の比較から確認する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CoverExample HomologicalComplex

/-- 定理16.25 の実例で、命題16.2 の恒等比較は空領域を含む任意の領域で同型。 -/
theorem cover_local (A : Set Unit) :
    Function.Bijective (lawOne input input ℚ (CellMap.identity diagram.cells) id rfl
      (CellMap.compatible_identity _) (CellMap.maps_identity _) A) := by
  have h := congrArg (fun f => homologyMap f 1)
    (Input.comparison_identity (input.restrict A) ℚ)
  dsimp only at h
  rw [homologyMap_id] at h
  change Function.Bijective (homologyMap
    ((input.restrict A).comparison (input.restrict A) ℚ (CellMap.identity _) id rfl
      (CellMap.compatible_identity _) (CellMap.maps_identity _)) 1).hom
  rw [h]
  exact Function.bijective_id

/-- 定理16.25 の交差で、恒等比較により q は同型、Z は零。 -/
theorem cover_conditions :
    let P := ofInput input
    let m := CellMap.identity diagram.cells
    let hm := CellMap.compatible_identity diagram.cells
    let hs := CellMap.maps_identity input.support
    let hv := input.maps_label input id rfl
    Function.Bijective (P.qMap P ℚ m id hm hs hv ∅ Set.univ) ∧
      P.lostSpace P ℚ m id hm hs hv ∅ Set.univ = ⊥ :=
  (law_iff input input ℚ (CellMap.identity _) id rfl (CellMap.compatible_identity _)
    (CellMap.maps_identity _) ∅ Set.univ (cover_local _) (cover_local _)).mp (cover_local _)

end SHIGURE.Diagnostic.Gluing
