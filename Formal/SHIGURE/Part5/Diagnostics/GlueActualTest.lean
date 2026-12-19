import Formal.SHIGURE.Part5.Diagnostics.GlueFocus
import Formal.SHIGURE.Part5.Diagnostics.GlueTest
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonExample

/-!
# 定理16.24　差制限と退化比較の具体例

## Implementation notes

異なる二点が選ぶ同一の面に差制限の切断を適用する。また第3章の二被覆のラベルで、比較で消える面が実セル交差に実在することを確かめる。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

/-- 定理16.24 の二点が別々に選ぶ面で、差制限の切断が値1を復元する。 -/
theorem common_section :
    let A := ({false} : Set Bool)
    let B := ({true} : Set Bool)
    let z : ((pair.meet A B).complex ℚ).X 2 := fun _ _ => 1
    (pair.row ℚ A B).g.f 2
      ((prodEquiv ((pair.part A).complex ℚ) ((pair.part B).complex ℚ) 2).symm
        (zeroExtend pair.support.f A B pair.values ℚ z)) () common = 1 := by
  intro A B z
  rw [Area.row_g_two_section]

open CoverExample

/-- 定理16.24 の交差で実際に見える面。両方で同じ Law 値を使う。 -/
def bothFace :
    (((ofInput input).meet Set.univ Set.univ).cells label).F :=
  ⟨(false,false),((),()),⟨⟨(face_mem_iff _).mpr rfl,Set.mem_univ _⟩,
    (face_mem_iff _).mpr rfl,Set.mem_univ _⟩,label_eq,label_eq⟩

/-- 定理16.24 の実セル交差の比較。二被覆の全退化比較は面での値を零に送る。 -/
theorem bothFace_zero :
    let P := ofInput input
    let f := P.rowMap P ℚ collapseAll id collapse_compatible collapse_maps
      (input.maps_label input id rfl) Set.univ Set.univ
    f.τ₃.f 2 (fun _ _ => 1) label bothFace = 0 := by
  intro P f
  dsimp only [f]
  erw [Area.rowMap_τ₃, Area.meetMap_eq, Area.map_eq, Family.map_f_two_apply]
  apply Eq.trans (CellMap.shortMap_τ₃_apply _ ℚ _ _ _)
  rfl

end SHIGURE.Diagnostic.Gluing
