import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 定理20.14　支持の包含による制限と比較の可換性

## Implementation notes

同じ支持セル系の恒等対応を二つの異なる範囲へ制限して、包含に沿う射を作る。
こうして可視頂点と辺と面の全てで制限を定めてから、対応の合成則を
コチェイン写像と H¹ へ移す。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r
noncomputable section

variable {T : Type v} {K : Cells.{u}} {B : Support K T}
  (hb : B.FaceMono) (Λ : Type r) [Field Λ] {A D E : Set T}

/-- 定理20.14 で支持の包含に沿って誘導される可視複体の制限。 -/
def restriction (h : A ⊆ D) :
    (B.visible hb D).cochains Λ ⟶ (B.visible hb A).cochains Λ :=
  Three.map (((CellMap.identity K).visibleMap hb hb (CellMap.maps_identity B) h).shortMap Λ
    ((CellMap.compatible_identity K).visibleMap hb hb (CellMap.maps_identity B) h))

/-- 定理20.14 の同じ範囲への制限は恒等射。 -/
theorem restriction_refl (A : Set T) :
    restriction hb Λ (Set.Subset.refl A) = 𝟙 ((B.visible hb A).cochains Λ) := by
  unfold restriction
  rw [Input.shortMap_congr Λ (hb := CellMap.compatible_identity (B.visible hb A))
    (CellMap.visibleMap_identity hb A), CellMap.shortMap_identity, Three.map_id]
  rfl

/-- 定理20.14 の二回の制限は包含の合成に沿う制限。 -/
theorem restriction_comp (h : A ⊆ D) (g : D ⊆ E) :
    restriction hb Λ (h.trans g) = restriction hb Λ g ≫ restriction hb Λ h := by
  unfold restriction
  rw [← Three.map_comp, ← CellMap.shortMap_thenMap]
  apply congrArg Three.map
  apply Input.shortMap_congr
  rw [← CellMap.visibleMap_thenMap]
  exact CellMap.visibleMap_congr (CellMap.identity_thenMap _).symm hb hb (h.trans g)

namespace Primitive

variable {S : Type s} {U : Type w} {M : Cells.{u}} (P : Primitive S T U K M)
  {X Y : Set U}

/-- 定理20.14 の制限と比較の自然性を命題16.2 の合成則から導く。 -/
theorem u_restriction (h : X ⊆ Y) :
    P.u Λ Y ≫ restriction P.left_mono Λ (Set.preimage_mono (f := P.ρ) h) =
      restriction P.right_mono Λ h ≫ P.u Λ X := by
  unfold u compareAt restriction
  rw [← Three.map_comp, ← Three.map_comp, ← CellMap.shortMap_thenMap,
    ← CellMap.shortMap_thenMap]
  apply congrArg Three.map
  apply Input.shortMap_congr
  exact (CellMap.visibleMap_inclusion P.cells P.left_mono P.right_mono P.left_mono P.right_mono
    (CellMap.maps_identity P.left) (CellMap.maps_identity P.right) (Set.preimage_mono h) h
    P.maps P.maps (Set.mapsTo_preimage P.ρ X) (Set.mapsTo_preimage P.ρ Y)).symm

/-- 定理20.14 の支持包含に沿う一次比較の正方形。 -/
theorem one_restriction (h : X ⊆ Y) :
    homologyMap (P.u Λ Y) 1 ≫
        homologyMap (restriction P.left_mono Λ (Set.preimage_mono (f := P.ρ) h)) 1 =
      homologyMap (restriction P.right_mono Λ h) 1 ≫ homologyMap (P.u Λ X) 1 := by
  rw [← homologyMap_comp, ← homologyMap_comp, P.u_restriction Λ h]

end Primitive
end
end SHIGURE.LawSupport
