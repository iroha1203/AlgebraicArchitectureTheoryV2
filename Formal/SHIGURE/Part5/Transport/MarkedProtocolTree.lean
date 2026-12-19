import Formal.SHIGURE.Part5.Transport.MarkedProtocolComparison

/-!
# 構成14.10b　各段階を保持する証人木

## Implementation notes

各節に印付きの一段階を置き、根を主要成分とする。枝があれば
左右の部分木は補助記録となる。比較射には形が一致することと
全ての節の比較を要求し、値や構造保存射が同じでも木を捨てない。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

/-- 一段階だけの記録と、二つの記録を保持する節からなる木の形。 -/
inductive Shape where
  /-- 補助記録を持たない。 -/
  | leaf
  /-- 第一、第二の記録を順に持つ。 -/
  | fork (first second : Shape)

/-- 根と各部分木の全ての節。 -/
def Slot : Shape → Type
  | .leaf => Unit
  | .fork a b => Option (Slot a ⊕ Slot b)

/-- 各形の主要成分を読む位置。 -/
def root : (s : Shape) → Slot s
  | .leaf => ()
  | .fork _ _ => none

/-- 印付き記録で全ての節を飾った木。 -/
structure Tree (A : Type v) where
  /-- 保存する証人の形。 -/
  shape : Shape
  /-- 主要成分と全ての補助成分。 -/
  entry : Slot shape → A

namespace Tree
variable {A : Type v} {B : Type v'}

/-- 主要記録。 -/
def main (x : Tree A) : A := x.entry (root x.shape)

/-- 一段の記録を木にする。 -/
def single (x : A) : Tree A := ⟨.leaf,fun _ => x⟩

/-- 主成分を新たに計算し、二つの記録をそのまま証人に残す。 -/
def join (x y : Tree A) (z : A) : Tree A where
  shape := .fork x.shape y.shape
  entry
    | none => z
    | some (.inl a) => x.entry a
    | some (.inr b) => y.entry b

/-- 全ての成分に同じ写像を適用する。 -/
def send (f : A → B) (x : Tree A) : Tree B := ⟨x.shape,fun a => f (x.entry a)⟩

/-- 二段階の記録を運ぶとき、各段階を保持したまま運ぶ。 -/
theorem send_join (f : A → B) (x y : Tree A) (z : A) :
    (x.join y z).send f = (x.send f).join (y.send f) (f z) := by
  refine congrArg (Tree.mk (.fork x.shape y.shape)) (funext ?_)
  rintro (_ | (i | i)) <;> rfl

variable [Groupoid.{w} A]

/-- 形を固定して全節の比較を指定する。 -/
inductive Hom : Tree A → Tree A → Type (max v w) where
  /-- 単に比較が存在するという条件ではなく各比較射を保持する。 -/
  | mk {s : Shape} {x y : Slot s → A} (f : ∀ i, x i ⟶ y i) : Hom ⟨s,x⟩ ⟨s,y⟩

/-- 成分ごとの恒等。 -/
def identity (x : Tree A) : Hom x x := .mk (fun _ => 𝟙 _)

/-- 成分ごとの合成。 -/
def comp : {x y z : Tree A} → Hom x y → Hom y z → Hom x z
  | _,_,_,.mk f,.mk g => .mk fun i => f i ≫ g i

/-- 成分ごとの逆。 -/
def reverse : {x y : Tree A} → Hom x y → Hom y x
  | _,_,.mk f => .mk fun i => inv (f i)

/-- 補助記録の全成分を保つ比較による亜群。 -/
instance groupoid : Groupoid (Tree A) where
  Hom := Hom
  id := identity
  comp := comp
  inv := reverse
  id_comp f := by cases f; exact congrArg Hom.mk (funext fun _ => Category.id_comp _)
  comp_id f := by cases f; exact congrArg Hom.mk (funext fun _ => Category.comp_id _)
  assoc f g h := by
    cases f
    cases g
    cases h
    exact congrArg Hom.mk (funext fun _ => Category.assoc _ _ _)
  inv_comp f := by cases f; exact congrArg Hom.mk (funext fun _ => IsIso.inv_hom_id _)
  comp_inv f := by cases f; exact congrArg Hom.mk (funext fun _ => IsIso.hom_inv_id _)

end Tree

variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 構成14.10b の主成分と補助証人を持つ生記録。 -/
abbrev Raw (O : Paths V ⥤ C) (P : C ⥤ Type m) := Tree (Step O P)

end SHIGURE.Transport.Execution.Marked
