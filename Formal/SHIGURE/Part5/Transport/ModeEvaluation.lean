import Formal.SHIGURE.Part5.Transport.ModeReading

/-!
# 構成14.4　意味圏の実現から原始評価を読む

## Implementation notes

各テストでの原始評価を第1章の構造として読む。方式の Law は実現の圏で
既に検査される。テストで直接読む正の Law にはそのテストでの証明を使う。
例えば層の存在式の局所証人を大域的な証人とみなすことはできない。
指定した Atom の輸送はこの入力に含めず、原始構造の射から計算する。
-/

open CategoryTheory
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {C : Type v} [Category.{w} C]

/-- 許可射に対する各テストでの評価と実際の担体写像。 -/
structure Evaluation (r : J ⥤ Base K) (p : C ⥤ J) where
  /-- このテストで読む値の構造と Law。 -/
  read (A : C) : Model (r.obj (p.obj A)).lang.P.theory
  /-- 読み取る各原始成分の保存式。 -/
  state {A B : C} (f : A ⟶ B) : StructureMap (read A).obj
    ((r.map (p.map f)).lang.names.restrict (read B).obj)
  /-- 単位の担体成分。 -/
  unit (A : C) (s) (x : (read A).obj.carrier s) : HEq ((state (𝟙 A)).onSort s x) x
  /-- 合成の担体成分。 -/
  comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (s) (x : (read A).obj.carrier s) :
    HEq ((state (f ≫ g)).onSort s x)
      ((state g).onSort ((r.map (p.map f)).lang.names.onSort s) ((state f).onSort s x))

namespace Evaluation
variable {r : J ⥤ Base K} {p : C ⥤ J} (D : Evaluation r p)

/-- 操作・関係・定義域・部分値・量の全てを取り出す。 -/
def functor : C ⥤ Native I where
  obj A := ⟨(r.obj (p.obj A)).lang,D.read A⟩
  map f := ⟨(r.map (p.map f)).lang,D.state f⟩
  map_id A := by
    refine Native.Hom.ext ?_ (fun s x => (D.unit A s x).trans
      (heq_of_eq (Native.id_apply _ s x).symm))
    change (r.map (p.map (𝟙 A))).lang = _
    rw [p.map_id, r.map_id]
    rfl
  map_comp f g := by
    refine Native.Hom.ext ?_ (fun s x => (D.comp f g s x).trans
      (heq_of_eq (overComp_apply (r.map (p.map f)).lang.names
        (r.map (p.map g)).lang.names (D.state f) (D.state g) s x).symm))
    change (r.map (p.map (f ≫ g))).lang = _
    rw [p.map_comp, r.map_comp]
    rfl

/-- 実際の値部分構造と全入力・値グラフを取り出す。 -/
def display : Display I C where
  values := D.functor ⋙ Values.read I
  facts := D.functor ⋙ Native.facts I
  label A := (native I).label (D.functor.obj A)
  natural f x := Native.facts_label (D.functor.map f) x

/-- 読み取ったグラフを含めて許可された底へ射影する。 -/
abbrev projection := Reading.projection r p D.display

/-- Reading の射を指定テストで評価したときの係数の固定。元の担体での固定は Row.Fixed で課す。 -/
theorem scalar {X Y : Reading r p D.display} (f : X ⟶ Y) :
    Values.Fixes ((Values.read I).map (D.functor.map f.arrow.map)) :=
  Total.map_fixes f.arrow

end Evaluation
end SHIGURE.Transport.Exact
