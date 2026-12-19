import Formal.SHIGURE.Part5.Transport.MixedComparison

/-!
# 命題14.6c　比較と単位の生成元上の値

## Implementation notes

関手の一致から来る等式の輸送は、担体をもとの型に同定できる場合に元を固定する。
単位についての特徴づけをこの同定で読み、合成比較が入れ子の葉を一つの葉に送ることを示す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q W : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (j : SemanticChanges.TensorTheory.Interpretation Q W)
  (p : SingleOutput P) (q : SingleOutput Q) (w : SingleOutput W) (b : A ⟶ B)

/-- モデルの等式の輸送は、もとの元に対応する値を返す。 -/
theorem transport {M N : Models P A} (e : M = N) (s)
    (x : M.obj.carrier s) (y : N.obj.carrier s) (h : HEq x y) :
    (eqToHom e).hom.onSort s x = y := by
  subst N
  exact eq_of_heq h

/-- 標準比較の成分の計算を実際の単位の像で判定する。 -/
theorem canonical_apply {F F' : Models P A ⥤ Models Q B} {G G' : Models Q B ⥤ Models P A}
    (a : F ⊣ G) (d : F' ⊣ G') (h : G = G') (M : Models P A) (s) (x : M.obj.carrier s)
    (y : (G.obj (F'.obj M)).obj.carrier s)
    (e : HEq ((d.unit.app M).hom.onSort s x) y) :
    (G.map ((canonical a d h).hom.app M)).hom.onSort s
      ((a.unit.app M).hom.onSort s x) = y := by
  change ((a.unit.app M ≫ G.map ((canonical a d h).hom.app M))).hom.onSort s x = _
  rw [canonical_unit]
  exact transport _ s _ y e

/-- 二つの随伴を合成したときの生成元の値。 -/
theorem canonical_comp_apply {D : Type (u+1)} [Category.{u} D]
    {F : Models P A ⥤ D} {G : D ⥤ Models P A}
    {H : D ⥤ Models Q B} {K : Models Q B ⥤ D}
    {F' : Models P A ⥤ Models Q B} {G' : Models Q B ⥤ Models P A}
    (a : F ⊣ G) (c : H ⊣ K) (d : F' ⊣ G') (h : K ⋙ G = G')
    (M : Models P A) (s) (x : M.obj.carrier s)
    (y : (G.obj (K.obj (F'.obj M))).obj.carrier s)
    (e : HEq ((d.unit.app M).hom.onSort s x) y) :
    (G.map (K.map ((canonical (a.comp c) d h).hom.app M))).hom.onSort s
      ((G.map (c.unit.app (F.obj M))).hom.onSort s ((a.unit.app M).hom.onSort s x)) = y := by
  have z := canonical_apply (a.comp c) d h M s x y e
  rw [Adjunction.comp_unit_app] at z
  exact z

end SHIGURE.Transport.Multilinear.Mixed
