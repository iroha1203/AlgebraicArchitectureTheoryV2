import Formal.SHIGURE.Part5.Transport.CompositionPairs

/-!
# 定理14.10　つなぎ目と二つの比較の輸送

## Implementation notes

同じ意味射の比較を始域と終域に射影する。
つなぎ目の同型の輸送に片側の比較の逆を挿入することで
二つの合成の間の可換正方形が得られる。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k u' v' i' k'
noncomputable section
namespace SHIGURE.Transport.Composition

variable {C : Type u} [Groupoid.{v} C] {A : Type i} [Category.{k} A]
    {Φ : C ⥤ ChangeGroupoid A}
    {D : Type u'} [Groupoid.{v'} D] {B : Type i'} [Category.{k'} B]
    {Ψ : D ⥤ ChangeGroupoid B} (L : C ⥤ D) (F : A ⥤ B)
    (κ : L ⋙ Ψ ≅ Φ ⋙ mapChanges F)

/-- 記録の対に関手を成分ごとに適用する。 -/
def both : Pair Φ ⥤ Pair Ψ :=
  pullbackMap L F.core L (Functor.isoWhiskerRight κ (target B))
    (Functor.isoWhiskerRight κ (source B))

/-- つなぎ目は輸送された終域比較と始域比較の逆の間に入る。 -/
theorem both_glue (x : Pair Φ) :
    ((both L F κ).obj x).iso.hom.iso.hom =
      (κ.hom.app x.fst).iso.hom.right ≫ F.map x.iso.hom.iso.hom ≫
        (κ.inv.app x.snd).iso.hom.left := rfl

/-- 第一段階の比較を運ぶ。 -/
theorem both_fst {x y : Pair Φ} (f : x ⟶ y) :
    ((both L F κ).map f).fst = L.map f.fst := rfl

/-- 第二段階の比較を運ぶ。 -/
theorem both_snd {x y : Pair Φ} (f : x ⟶ y) :
    ((both L F κ).map f).snd = L.map f.snd := rfl

/-- 中間で生じる始域同型とその逆を消す。 -/
theorem cancel_source (x : C) :
    (κ.inv.app x).iso.hom.left ≫ (κ.hom.app x).iso.hom.left = 𝟙 _ := by
  exact congrArg (fun f : (Φ ⋙ mapChanges F).obj x ⟶ (Φ ⋙ mapChanges F).obj x =>
    f.iso.hom.left) (κ.inv_hom_id_app x)

/-- 合成後に意味関手を施す経路と、輸送した二辺を合成する経路の正方形。 -/
theorem outer (x : Pair Φ) :
    (κ.hom.app x.fst).iso.hom.left ≫ F.map (composite Φ x) =
      composite Ψ ((both L F κ).obj x) ≫ (κ.hom.app x.snd).iso.hom.right := by
  have e (c : C) : (κ.hom.app c).iso.hom.left ≫ F.map (Φ.obj c).of.hom =
      (Ψ.obj (L.obj c)).of.hom ≫ (κ.hom.app c).iso.hom.right :=
    (κ.hom.app c).iso.hom.w
  change _ ≫ F.map ((Φ.obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫ (Φ.obj x.snd).of.hom) =
    ((Ψ.obj (L.obj x.fst)).of.hom ≫ ((both L F κ).obj x).iso.hom.iso.hom ≫
      (Ψ.obj (L.obj x.snd)).of.hom) ≫ _
  rw [both_glue,F.map_comp,F.map_comp,← Category.assoc,e]
  simp only [Category.assoc]
  rw [← e x.snd,← Category.assoc (κ.inv.app x.snd).iso.hom.left,cancel_source,
    Category.id_comp]

end SHIGURE.Transport.Composition
