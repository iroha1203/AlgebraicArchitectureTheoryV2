import Mathlib.CategoryTheory.Functor.Category

/-!
# 付録D.2　共通の表示を経由する二つの比較

## Implementation notes

根の直像と複体で同じ図式を使う。重なりをさらに制限するときは共通表示への
基底変更を合成した後に等式を調べ、大域から重なりへの二つの制限は共通表示への
同じ矢印になることを使う。
-/

open CategoryTheory
namespace SHIGURE.Diagnostic.Scalar

variable {C D : Type*} [Category* C] [Category* D]

/-- 付録D.2 の二重の重なりから三重の重なりへの比較。
二つのチャートの共通表示への射に基底変更の合成則を課す。 -/
theorem map_comparison {X Y Z : C} {X' Y' Z' : D} (T : C ⥤ D)
    (a : X ≅ Z) (b : Y ≅ Z) (a' : X' ≅ Z') (b' : Y' ≅ Z')
    (i : T.obj X ⟶ X') (j : T.obj Y ⟶ Y') (v : T.obj Z ⟶ Z')
    (ha : T.map a.hom ≫ v = i ≫ a'.hom) (hb : T.map b.hom ≫ v = j ≫ b'.hom) :
    T.map (a.hom ≫ b.inv) ≫ j = i ≫ a'.hom ≫ b'.inv := by
  apply (cancel_mono b'.hom).mp
  rw [Category.assoc, ← hb, ← Category.assoc, ← Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ha, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- 付録D.2 の大域から二重の重なりへの二つの制限の一致。
共通表示への射を二経路で計算すれば、二つの制限を結ぶ射は指定の比較になる。 -/
theorem glue_comparison {W X Y Z : C} (a : X ≅ Z) (b : Y ≅ Z)
    (i : W ⟶ X) (j : W ⟶ Y) (v : W ⟶ Z)
    (ha : i ≫ a.hom = v) (hb : j ≫ b.hom = v) :
    i ≫ a.hom ≫ b.inv = j := by
  rw [← Category.assoc, ha, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SHIGURE.Diagnostic.Scalar
