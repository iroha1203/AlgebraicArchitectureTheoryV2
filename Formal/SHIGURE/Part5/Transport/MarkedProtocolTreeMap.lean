import Formal.SHIGURE.Part5.Transport.MarkedProtocolTree

/-!
# 構成14.10b　補助証人の輸送関手

## Implementation notes

根への射影と全節への関手の作用を定義する。
どの形の証人を持つ場合も、意味射の抽出は根の比較にだけ依存する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Tree

variable {A : Type v} {B : Type v'} [Groupoid.{w} A] [Groupoid.{w'} B]

/-- 根の比較を取り出す。 -/
def top : {x y : Tree A} → Hom x y → (x.main ⟶ y.main)
  | _,_,.mk (s := s) f => f (root s)

/-- 主要記録の射影。 -/
def project (A : Type v) [Groupoid.{w} A] : Tree A ⥤ A where
  obj := main
  map := top
  map_id _ := rfl
  map_comp f g := by cases f; cases g; rfl

/-- 全節での比較を移す。 -/
def sendHom (F : A ⥤ B) : {x y : Tree A} → Hom x y → Hom (x.send F.obj) (y.send F.obj)
  | _,_,.mk f => .mk fun i => F.map (f i)

/-- 成分ごとの関手を補助証人に延長する。 -/
def map (F : A ⥤ B) : Tree A ⥤ Tree B where
  obj := send F.obj
  map := sendHom F
  map_id _ := congrArg Hom.mk (funext fun _ => F.map_id _)
  map_comp f g := by
    cases f
    cases g
    exact congrArg Hom.mk (funext fun _ => F.map_comp _ _)

/-- 根の比較の像は移した比較の根である。 -/
theorem map_top (F : A ⥤ B) {x y : Tree A} (f : x ⟶ y) :
    (project B).map ((map F).map f) = F.map ((project A).map f) := by cases f; rfl

/-- 補助記録の形の違いは生記録の比較を妨げる。 -/
theorem no_join_single (x y : Tree A) (z a : A) : IsEmpty (x.join y z ⟶ single a) :=
  ⟨fun f => by cases f⟩

end SHIGURE.Transport.Execution.Marked.Tree
