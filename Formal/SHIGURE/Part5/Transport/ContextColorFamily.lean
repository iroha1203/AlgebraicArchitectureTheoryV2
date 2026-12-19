import Formal.SHIGURE.Part5.Transport.ContextColorChange
import Formal.SHIGURE.Part5.Transport.ContextExampleFamily

/-!
# 定理14.10　異なる記録を比較する解族

## Implementation notes

色を忘れてビットを読む評価は非厳密な比較を通しても同じ値を返す。
始域と終域の双方で構成8.8 に接続する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors

variable (p : EndpointChoice)

/-- 同定付き記録の補助ビット。 -/
def read : (system p).Tests :=
  fun _ => .leaf {
    obj := fun x => (show Entry from x.fst.obj).2
    map := fun f => f.fst.hom.2
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }

/-- 色を統一しても補助ビットを読む評価は整合する。 -/
theorem aligned :
    Formula.Aligned (X := (system p).Marked) (Y := (system p).Marked)
      (E := (system p).E) (E' := (system p).E)
      (fun f => ((system p).move (read p) f).marked)
      (fun f => ((system p).move (read p) f).marked)
      (fun a => ((action p).across (read p) (read p) a).marked)
      (read p) (read p) (action p).j Varying.tree :=
  .leaf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 二文脈間の色の変更を使う解族の擬自然変換。 -/
def comparison :
    FamilyComparison ((system p).family (read p) (aligned p).source)
      ((system p).family (read p) (aligned p).target) :=
  (action p).alignedComparison (read p) (read p)
    (aligned p) (fun _ {_} _ => Set.mem_univ _)
    (fun _ _ => Varying.point_ext _ _) (fun _ => Varying.point_ext _ _)

end SHIGURE.Transport.Solution.TwoColors
