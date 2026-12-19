import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPart

/-!
# 構成14.10b　次数を指定した多項式実現の意味圏

## Implementation notes

命題7.9 の原始操作と観測の次数条件を、固定した観測対象上の図式に課す。
観測を保つ自然変換の全体には非線形な写像も入るため、充満部分圏を取ると
状態射の線形性を失う。そこで各成分が加群層の射から来る自然変換を射とする。
-/

open AlgebraicGeometry CategoryTheory
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
open Carrier
variable {X : Scheme.{u}} {V : Type v} [Quiver.{v} V]

/-- 構成14.10b の観測付き実行図式に命題7.9 の次数指定を課した対象。 -/
@[ext] structure Model (d : Bounds V) (O : Paths V ⥤ Carrier X) where
  /-- 観測の自然性と経路の Law を備えた図式。 -/
  obj : Over O
  /-- 各生成辺と観測の次数上限。 -/
  bound : Within d (State.underlying obj)

namespace Model
variable {d : Bounds V} {O : Paths V ⥤ Carrier X}

/-- 命題7.9 の線形な状態射は、観測を保つ恒等射と合成で閉じる。 -/
instance category : Category (Model d O) where
  Hom A B := {f : A.obj ⟶ B.obj // ∀ a, linearMaps X (f.left.app a)}
  id A := ⟨𝟙 A.obj,fun _ => (linearMaps X).id_mem _⟩
  comp f g := ⟨f.val ≫ g.val,fun a =>
    (linearMaps X).comp_mem _ _ (f.property a) (g.property a)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- 意味射の等号を観測付き図式の射に帰着する。 -/
@[ext] theorem hom_ext {A B : Model d O} {f g : A ⟶ B} (h : f.val = g.val) : f = g :=
  Subtype.ext h

/-- 構成14.10b の共通の図式へ次数条件と線形性を忘れて移る。 -/
def forget (d : Bounds V) (O : Paths V ⥤ Carrier X) : Model d O ⥤ Over O where
  obj := Model.obj
  map f := f.val

/-- 図式上で同じ自然変換なら、多項式実現の意味射としても一致する。 -/
instance faithful (d : Bounds V) (O : Paths V ⥤ Carrier X) : (forget d O).Faithful where
  map_injective := fun h => hom_ext h

end Model
end SHIGURE.Transport.Execution.Marked.Poly
