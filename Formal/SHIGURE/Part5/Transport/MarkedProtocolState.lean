import Formal.SHIGURE.Part5.Transport.ProtocolRestriction

/-!
# 構成14.10b　Law を課す前の両端

## Implementation notes

定義8.1 の生の担体と原始操作を保持する。定義2.11 の実行圏の
全ての射に操作を割り当てる。恒等律・合成律・観測の自然性は別に検査する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

/-- 実行圏の全ての操作と観測。 -/
structure State {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    (O : Paths V ⥤ C) where
  /-- 各頂点の担体と経路ごとの操作。 -/
  left : Paths V ⥤q C
  /-- 自然性をまだ課さない観測。 -/
  obs : ∀ a, left.obj a ⟶ O.obj a

namespace State
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {A B D : State O}

/-- Law と独立な、全ての操作と観測の保存。 -/
structure Hom (A B : State O) where
  /-- 状態写像。 -/
  app : ∀ a, A.left.obj a ⟶ B.left.obj a
  /-- 経路ごとの操作の保存。 -/
  naturality : ∀ {a b} (e : a ⟶ b), A.left.map e ≫ app b = app a ≫ B.left.map e
  /-- 固定観測を保つ。 -/
  over : ∀ a, app a ≫ B.obs a = A.obs a

/-- 各状態写像による外延性。 -/
@[ext] theorem Hom.ext {f g : Hom A B} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  congr

/-- 恒等の状態写像。 -/
def identity (A : State O) : Hom A A :=
  ⟨fun _ => 𝟙 _,fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun _ => Category.id_comp _⟩

/-- 操作と観測を保つ写像を合成する。 -/
def comp (f : Hom A B) (g : Hom B D) : Hom A D where
  app a := f.app a ≫ g.app a
  naturality e := by rw [← Category.assoc,f.naturality,Category.assoc,g.naturality,Category.assoc]
  over a := by rw [Category.assoc,g.over,f.over]

/-- 生の構造保存写像の圏。 -/
instance category : Category (State O) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- 各頂点で担体を読む。 -/
def atPoint (O : Paths V ⥤ C) (a : Paths V) : State O ⥤ C where
  obj X := X.left.obj a
  map f := f.app a

/-- 既存の protocol の生の成分。 -/
def underlying (X : Over O) : State O := ⟨X.left.toPrefunctor,X.hom.app⟩

/-- 式 (2.14) の三族。 -/
structure Lawful (A : State O) : Prop where
  /-- 空経路の操作。 -/
  map_id : ∀ a, A.left.map (𝟙 a) = 𝟙 _
  /-- 経路の連結。 -/
  map_comp : ∀ {a b c} (e : a ⟶ b) (f : b ⟶ c), A.left.map (e ≫ f) = A.left.map e ≫ A.left.map f
  /-- 操作と観測の可換式。 -/
  naturality : ∀ {a b} (e : a ⟶ b), A.left.map e ≫ A.obs b = A.obs a ≫ O.map e

/-- 観測付きの図式は全ての Law を満たす。 -/
theorem lawful (X : Over O) : (underlying X).Lawful :=
  ⟨X.left.map_id,X.left.map_comp,fun e => X.hom.naturality e⟩

/-- 許容性を検査して初めて図式を構成する。 -/
def model (A : State O) (h : A.Lawful) : Over O :=
  Over.mk (show (⟨A.left.obj,A.left.map,h.map_id,h.map_comp⟩ : Paths V ⥤ C) ⟶ O from
    ⟨A.obs,fun _ _ e => h.naturality e⟩)

end State

end SHIGURE.Transport.Execution.Marked
