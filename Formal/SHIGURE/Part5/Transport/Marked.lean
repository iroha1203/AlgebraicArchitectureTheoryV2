import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# 構成15.6　冪等射と交換する変更と比較の圏

## Implementation notes

比較は Mathlib の矢印圏で扱う。まず端点の圏を作ると、比較と変更の三つの可換式が矢印圏の射のデータに一致する。端点の恒等射は元の圏の恒等射であり、正規化した後にはじめて指定された冪等射になる。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization

/-- 構成15.6 の端点。Karoubi 圏の対象データを使い、変更の圏に固有の型を付ける。 -/
structure Marked (C : Type u) [Category.{v} C] where
  /-- 端点と指定された冪等射。 -/
  point : Karoubi C

namespace Marked

variable {C : Type u} [Category.{v} C] {X Y Z : Marked C}

/-- 構成15.6 の端点の変更。冪等射との可換性だけを要求する。 -/
@[ext] structure Hom (X Y : Marked C) where
  /-- 元の圏での射。 -/
  f : X.point.X ⟶ Y.point.X
  /-- 両端の冪等射との可換性。 -/
  comm : X.point.p ≫ f = f ≫ Y.point.p

/-- 構成15.6 の端点の圏。可換性を貼り合わせて合成する。 -/
instance category : Category.{v} (Marked C) where
  Hom := Hom
  id X := ⟨𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩
  comp a b := ⟨a.f ≫ b.f, by
    rw [← Category.assoc, a.comm, Category.assoc, b.comm, Category.assoc]⟩
  id_comp a := Hom.ext (Category.id_comp a.f)
  comp_id a := Hom.ext (Category.comp_id a.f)
  assoc a b c := Hom.ext (Category.assoc a.f b.f c.f)

/-- 構成15.6 の端点の射の外延性。 -/
@[ext] theorem hom_ext {a b : X ⟶ Y} (h : a.f = b.f) : a = b := Hom.ext h

/-- 構成15.6 の正規化前の恒等変更について、`simp` はその成分を元の圏の恒等射に簡約する。 -/
@[simp] theorem id_f (X : Marked C) : (𝟙 X : X ⟶ X).f = 𝟙 X.point.X := rfl

/-- 構成15.6 の合成変更について、`simp` は合成の成分を元の圏での各成分の合成に簡約する。 -/
@[simp] theorem comp_f (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).f = a.f ≫ b.f := rfl

/-- 構成15.6 の比較を元の圏に戻すための端点の忘却関手。 -/
@[simps] def underlying (C : Type u) [Category.{v} C] : Marked C ⥤ C where
  obj X := X.point.X
  map a := a.f

/-- 構成15.6 の冪等射付き比較の圏。射の可換正方形は両端の変更からなる。 -/
abbrev Comparison (C : Type u) [Category.{v} C] := Arrow (Marked C)

/-- 構成15.6 の変更を冪等射なしの比較の圏に送る。 -/
def forget (C : Type u) [Category.{v} C] : Comparison C ⥤ Arrow C :=
  (underlying C).mapArrow

end Marked

end SHIGURE.Transport.Normalization
