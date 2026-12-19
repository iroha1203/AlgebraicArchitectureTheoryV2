import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopy

/-!
# 構成14.10b　逆像の標準比較と印

## Implementation notes

相対テストの恒等と二段の構造射に対する標準比較で、
局所分裂座標を選ばずに全ての切断を比較する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)

/-- 二段の制限を一つのテスト射として読む。 -/
def composite (k : Z ⟶ Y) (l : (Over.map k).obj H ⟶ W) :
    (Over.map (k ≫ f)).obj H ⟶ U :=
  (Over.mapComp k f).hom.app H ≫ (Over.map f).map l ≫ g

/-- 恒等射上の係数変更における印。 -/
theorem mark_id (A : ZariskiSheaf X) (x : (sections U).obj A) :
    (sections U).map ((Scheme.zariskiTopology.overMapPullbackId (Type u) X).hom.app A)
      ((mark (𝟙 X) ((Over.mapId X).hom.app U)).app A x) = x := by
  change A.val.map ((Over.mapId X).inv.app U).op (A.val.map ((Over.mapId X).hom.app U).op x) = x
  rw [← FunctorToTypes.map_comp_apply,← op_comp,Iso.inv_hom_id_app,op_id,FunctorToTypes.map_id_apply]

/-- 合成の標準比較で、各切断の制限は直接の逆像に一致する。 -/
theorem mark_comp (k : Z ⟶ Y) (l : (Over.map k).obj H ⟶ W)
    (A : ZariskiSheaf X) (x : (sections U).obj A) :
    (sections H).map ((Scheme.zariskiTopology.overMapPullbackComp (Type u) k f).hom.app A)
      ((mark k l).app ((pull f).obj A) ((mark f g).app A x)) =
        (mark (k ≫ f) (composite f g k l)).app A x := by
  change A.val.map ((Over.mapComp k f).hom.app H).op
    (A.val.map ((Over.map f).map l).op (A.val.map g.op x)) =
    A.val.map (((Over.mapComp k f).hom.app H ≫ (Over.map f).map l ≫ g).op) x
  rw [op_comp,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]

end SHIGURE.Transport.Execution.Marked.Change.Copy
