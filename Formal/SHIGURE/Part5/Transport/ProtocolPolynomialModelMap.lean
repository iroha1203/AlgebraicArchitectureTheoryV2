import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModels

/-!
# 構成14.10b　多項式実現の意味圏における宣言制限と係数変更

## Implementation notes

固定観測上の図式には共通の制限関手と係数変更関手を用いる。
多項式表示の選び直しを避け、各生成辺と観測の次数条件を運ぶ。
状態射の係数変更では、命題7.9 の加群層の射の逆像を各頂点で用いる。
-/

open AlgebraicGeometry CategoryTheory
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
open Carrier
variable {X Y : Scheme.{u}} {V L : Type v} [Quiver.{v} V] [Quiver.{v} L]

/-- 構成14.10b の制限関手。残る頂点で状態射の線形性を取り出す。 -/
def selectModel (j : L ⥤q V) (d : Bounds V) (O : Paths V ⥤ Carrier X) :
    Model d O ⥤ Model (d.keep j) (paths j ⋙ O) where
  obj A := ⟨(select j O).obj A.obj,A.bound.keep j⟩
  map h := ⟨(select j O).map h.val,fun a => h.property ((paths j).obj a)⟩
  map_id A := Model.hom_ext ((select j O).map_id A.obj)
  map_comp h k := Model.hom_ext ((select j O).map_comp h.val k.val)

/-- 構成14.10b の係数変更関手。次数上限を保ち、線形な状態射を線形な状態射に送る。 -/
def pullModel (f : Y ⟶ X) (d : Bounds V) (O : Paths V ⥤ Carrier X) :
    Model d O ⥤ Model d (O ⋙ pull f) where
  obj A := ⟨(Change.models (pull f) O).obj A.obj,A.bound.change f⟩
  map h := ⟨(Change.models (pull f) O).map h.val,fun a => pull_linear f (h.property a)⟩
  map_id A := Model.hom_ext ((Change.models (pull f) O).map_id A.obj)
  map_comp h k := Model.hom_ext ((Change.models (pull f) O).map_comp h.val k.val)

/-- 宣言制限は構成14.10b の観測付き図式への忘却と可換。 -/
theorem selectModel_forget (j : L ⥤q V) (d : Bounds V) (O : Paths V ⥤ Carrier X) :
    selectModel j d O ⋙ Model.forget (d.keep j) (paths j ⋙ O) =
      Model.forget d O ⋙ select j O := rfl

/-- 係数変更は構成14.10b の観測付き図式への忘却と可換。 -/
theorem pullModel_forget (f : Y ⟶ X) (d : Bounds V) (O : Paths V ⥤ Carrier X) :
    pullModel f d O ⋙ Model.forget d (O ⋙ pull f) =
      Model.forget d O ⋙ Change.models (pull f) O := rfl

/-- 設定14.9(4) の交換式を多項式実現の全ての意味射で得る。 -/
theorem selectModel_pullModel (j : L ⥤q V) (f : Y ⟶ X) (d : Bounds V)
    (O : Paths V ⥤ Carrier X) :
    selectModel j d O ⋙ pullModel f (d.keep j) (paths j ⋙ O) =
      pullModel f d O ⋙ selectModel j d (O ⋙ pull f) := rfl

end SHIGURE.Transport.Execution.Marked.Poly
