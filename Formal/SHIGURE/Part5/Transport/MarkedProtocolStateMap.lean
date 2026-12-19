import Formal.SHIGURE.Part5.Transport.MarkedProtocolState

/-!
# 構成14.10b　生の構造同型と図式の同型

## Implementation notes

頂点での同型を用いて Law を運び、許容される両端の間で
同じ状態写像を観測付き図式の同型として用いる。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

namespace State
variable {A B : State O}

/-- 各頂点での担体の同型。 -/
def vertex (f : A ≅ B) (a : Paths V) : A.left.obj a ≅ B.left.obj a :=
  (atPoint O a).mapIso f

/-- 全ての生の構造同型が Law を保つ。 -/
theorem transfer (f : A ≅ B) (h : A.Lawful) : B.Lawful where
  map_id a := by
    apply (cancel_epi (vertex f a).hom).mp
    change f.hom.app a ≫ B.left.map _ = f.hom.app a ≫ 𝟙 _
    rw [← f.hom.naturality,h.map_id,Category.id_comp,Category.comp_id]
  map_comp {a b c} e g := by
    apply (cancel_epi (vertex f a).hom).mp
    change f.hom.app a ≫ B.left.map _ = f.hom.app a ≫ _ ≫ _
    rw [← f.hom.naturality,h.map_comp,Category.assoc,f.hom.naturality g,
      ← Category.assoc,f.hom.naturality e,Category.assoc]
  naturality {a b} e := by
    apply (cancel_epi (vertex f a).hom).mp
    change f.hom.app a ≫ B.left.map _ ≫ _ = f.hom.app a ≫ _ ≫ _
    rw [← Category.assoc,← f.hom.naturality,Category.assoc,f.hom.over,
      ← Category.assoc,f.hom.over,h.naturality]

/-- 構造保存写像を観測上の射に戻す。 -/
def realize (f : A ⟶ B) (ha : A.Lawful) (hb : B.Lawful) :
    A.model ha ⟶ B.model hb :=
  Over.homMk (show (A.model ha).left ⟶ (B.model hb).left from
    ⟨f.app,fun _ _ e => f.naturality e⟩) (NatTrans.ext (funext f.over))

/-- 両端の Law が確認できれば同型もそのまま図式の同型となる。 -/
def realizeIso (f : A ≅ B) (ha : A.Lawful) (hb : B.Lawful) :
    A.model ha ≅ B.model hb where
  hom := realize f.hom ha hb
  inv := realize f.inv hb ha
  hom_inv_id := Over.OverMorphism.ext
    (NatTrans.ext (funext fun a => (vertex f a).hom_inv_id))
  inv_hom_id := Over.OverMorphism.ext
    (NatTrans.ext (funext fun a => (vertex f a).inv_hom_id))


/-- 任意の経路関手に沿い元の全ての操作をそのまま選ぶ。 -/
def pull {U : Type u} [Quiver.{u} U] (i : Paths U ⥤ Paths V) (O : Paths V ⥤ C) :
    State O ⥤ State (i ⋙ O) where
  obj X := ⟨i.toPrefunctor ⋙q X.left,fun a => X.obs (i.obj a)⟩
  map f := ⟨fun a => f.app (i.obj a),fun e => f.naturality (i.map e),fun a => f.over (i.obj a)⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- 実行の Law と観測の自然性を各経路の制限で保つ。 -/
theorem lawful_pull {U : Type u} [Quiver.{u} U] (i : Paths U ⥤ Paths V) (h : A.Lawful) :
    ((pull i O).obj A).Lawful where
  map_id a := (congrArg A.left.map (i.map_id a)).trans (h.map_id _)
  map_comp e g := (congrArg A.left.map (i.map_comp e g)).trans (h.map_comp _ _)
  naturality e := h.naturality (i.map e)

end State

end SHIGURE.Transport.Execution.Marked
