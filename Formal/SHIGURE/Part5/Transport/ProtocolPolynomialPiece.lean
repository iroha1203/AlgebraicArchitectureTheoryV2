import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelMap

/-!
# 構成14.10b　指定部分図式と線形な同定

## Implementation notes

任意の添字関手で取り出す図式は合成経路を含み得る。
固定部分の同定は観測を保つ線形な自然同型とし、各経路には元の操作を使う。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
variable {K : Type w} [Category.{z} K]

/-- 指定された部分の観測付き図式。 -/
structure Piece (N : K ⥤ Carrier X) where
  /-- 指定した経路の作用と観測を備えた図式。 -/
  obj : Over N

namespace Piece
variable {N : K ⥤ Carrier X}

/-- 指定部分でも射は線形なものに限る。 -/
instance category : Category (Piece N) where
  Hom A B := {h : A.obj ⟶ B.obj // ∀ i, linearMaps X (h.left.app i)}
  id A := ⟨𝟙 A.obj,fun _ => (linearMaps X).id_mem _⟩
  comp h k := ⟨h.val ≫ k.val,fun i =>
    (linearMaps X).comp_mem _ _ (h.property i) (k.property i)⟩
  id_comp h := Subtype.ext (Category.id_comp h.val)
  comp_id h := Subtype.ext (Category.comp_id h.val)
  assoc h k l := Subtype.ext (Category.assoc h.val k.val l.val)

/-- 指定部分の線形な射を係数変更する。 -/
def change (f : Y ⟶ X) (N : K ⥤ Carrier X) : Piece N ⥤ Piece (N ⋙ pull f) where
  obj A := ⟨(Change.models (pull f) N).obj A.obj⟩
  map h := ⟨(Change.models (pull f) N).map h.val,fun i => pull_linear f (h.property i)⟩
  map_id _ := Subtype.ext ((Change.models (pull f) N).map_id _)
  map_comp _ _ := Subtype.ext ((Change.models (pull f) N).map_comp _ _)

/-- 添字関手で選んだ部分を取る。 -/
def take (d : Bounds V) (O : Paths V ⥤ Carrier X) (i : K ⥤ Paths V) :
    Model d O ⥤ Piece (i ⋙ O) where
  obj A := ⟨(Over.post ((Functor.whiskeringLeft _ _ _).obj i)).obj A.obj⟩
  map h := ⟨(Over.post ((Functor.whiskeringLeft _ _ _).obj i)).map h.val,fun k => h.property (i.obj k)⟩
  map_id _ := Subtype.ext (Over.OverMorphism.ext rfl)
  map_comp _ _ := Subtype.ext (Over.OverMorphism.ext rfl)

end Piece

end SHIGURE.Transport.Execution.Marked.Poly
