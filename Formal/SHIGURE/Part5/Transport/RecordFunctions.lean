import Formal.SHIGURE.Part5.Transport.RecordRelation

/-!
# 系14.5a　写像を選んだ記録

## Implementation notes

任意の二つの担体の間で写像を一つ選ぶ。比較射には写像との正方形の可換性を
課す。図式の同型による共役とその逆でこの条件を直接確認する。
-/

open CategoryTheory
universe u v r
noncomputable section
namespace SHIGURE.Transport.Exact.Witnesses

variable {D : Type u} [Category.{v} D] (F G : D ⥤ Type r)

/-- 図式から読み出す二つの型の間で選んだ写像の比較。 -/
def functions : Witnesses D where
  obj X := F.obj X → G.obj X
  keeps f w w' := ∀ x, G.map f (w x) = w' (F.map f x)
  unit w x := by rw [FunctorToTypes.map_id_apply,FunctorToTypes.map_id_apply]
  comp {X Y Z f g x y z} h k a := by
    rw [FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply,h,k]
  transport i := Equiv.arrowCongr (F.mapIso i).toEquiv (G.mapIso i).toEquiv
  forward i w x := by
    change G.map i.hom (w x) = G.map i.hom (w (F.map i.inv (F.map i.hom x)))
    rw [← FunctorToTypes.map_comp_apply,i.hom_inv_id,FunctorToTypes.map_id_apply]
  backward i w x := by
    change G.map i.inv (G.map i.hom (w (F.map i.inv x))) = _
    rw [← FunctorToTypes.map_comp_apply,i.hom_inv_id,FunctorToTypes.map_id_apply]

/-- 選んだ写像の輸送は始域と終域の両方の座標変更を使う。 -/
theorem functions_apply {X Y : D} (i : X ≅ Y) (w : F.obj X → G.obj X) (x : F.obj Y) :
    ((functions F G).transport i w : F.obj Y → G.obj Y) x =
      G.map i.hom (w (F.map i.inv x)) := rfl

end SHIGURE.Transport.Exact.Witnesses
