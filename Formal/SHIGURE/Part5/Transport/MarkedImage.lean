import Formal.SHIGURE.Part5.Transport.Marked

/-!
# 構成15.6　両端を冪等射で圧縮する関手

## Implementation notes

端点で一度関手性を証明すれば、矢印圏では比較と左右の変更が同じ式で写る。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization
namespace Marked
variable {C : Type u} [Category.{v} C] {X Y Z : Marked C}

/-- 構成15.6 で両端に指定された冪等射を作用させる。 -/
def compress (a : X ⟶ Y) : X.point ⟶ Y.point :=
  ⟨X.point.p ≫ a.f ≫ Y.point.p, by simp⟩

/-- 構成15.6 の両端の表示。 -/
theorem compress_f (a : X ⟶ Y) :
    (compress a).f = X.point.p ≫ a.f ≫ Y.point.p := rfl

/-- 構成15.6 の終域だけを用いる表示。 -/
theorem compress_target (a : X ⟶ Y) : (compress a).f = a.f ≫ Y.point.p := by
  rw [compress_f, ← Category.assoc, a.comm, Category.assoc, Y.point.idem]

/-- 構成15.6 の始域だけを用いる表示。 -/
theorem compress_source (a : X ⟶ Y) : (compress a).f = X.point.p ≫ a.f :=
  (compress_target a).trans a.comm.symm

/-- 構成15.6 の正規化を各端点で行う関手。 -/
def observe (C : Type u) [Category.{v} C] : Marked C ⥤ Karoubi C where
  obj X := X.point
  map a := compress a
  map_id X := by
    apply Karoubi.hom_ext
    rw [compress_target, id_f, Category.id_comp, Karoubi.id_f]
  map_comp a b := by
    apply Karoubi.hom_ext
    rw [Karoubi.comp_f, compress_target, compress_target a, compress_target b, comp_f,
      Category.assoc, Category.assoc, ← compress_f, compress_target]

/-- 構成15.6 の正規化関手。 -/
def normalize (C : Type u) [Category.{v} C] : Comparison C ⥤ Arrow (Karoubi C) :=
  (observe C).mapArrow

end Marked

end SHIGURE.Transport.Normalization
