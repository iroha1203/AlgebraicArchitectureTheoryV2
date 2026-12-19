import Formal.SHIGURE.Part5.Diagnostics.SplitLabel
import Formal.SHIGURE.Part5.Diagnostics.GlobalTest

/-!
# 定理16.25　二つのラベルでの成分制限

## Implementation notes

同じ面を読む二つのラベルで異なる値を置き、一つの射影で失う情報をもう一方が復元することを調べる。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect CategoryTheory.Limits
namespace Area

/-- 定理16.25 の例。二つのラベルで定理16.24 の三重出現の面を同時に読む。 -/
def twice : Area Example.loop Bool Bool :=
  ⟨pair.support,pair.mono,fun _ => Set.univ⟩

/-- 定理16.25 の成分射影は他のラベルの値を混ぜない。 -/
theorem twice_select :
    let P := twice.meet {false} {true}
    let z : (P.complex ℚ).X 2 := fun l _ => cond l 1 0
    (P.select ℚ true).f 2 z ⟨true,rfl⟩ common = 1 ∧
    (P.select ℚ false).f 2 z ⟨false,rfl⟩ common ≠ 1 :=
  ⟨rfl,zero_ne_one⟩

/-- 定理16.25 の交差で恒等比較を零次の射影へ渡す。 -/
theorem twice_coord (l : Bool)
    (x : ((twice.meet {false} {true}).complex ℚ).homology 0) :
    let P := twice.meet {false} {true}
    let m := CellMap.identity Example.loop
    let hm := CellMap.compatible_identity Example.loop
    let hs := CellMap.maps_identity P.support
    P.coord ℚ 0 l ((homologyMap (P.map P ℚ m id hm hs (fun _ _ h => h)) 0).hom x) =
      (homologyMap ((P.single l).map (P.single l) ℚ m id hm hs (fun _ _ h => h)) 0).hom
        (P.coord ℚ 0 l x) :=
  (twice.meet {false} {true}).coord_map _ ℚ _ id _ _ (fun _ _ h => h) 0 l x

end Area

end SHIGURE.Diagnostic.Gluing
