import Formal.SHIGURE.Part5.Transport.CompositionComparison

/-!
# 定理14.10　擬関手表示の比較を挿入する

## Implementation notes

意味関手を標準同型に沿って変更し、同じ記録輸送に対する新しい比較を作る。
合成の中間の同定では標準比較の自然性によって二つの成分が消える。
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
    {G : A ⥤ B} (e : F ≅ G)

/-- 指定された意味射の比較に標準比較を続ける。 -/
def insert : L ⋙ Ψ ≅ Φ ⋙ mapChanges G :=
  κ ≪≫ Functor.isoWhiskerLeft Φ (mapChangesIso e)

/-- 同型の挿入後に中間同定の像は変わらない。 -/
theorem insert_glue (x : Pair Φ) :
    ((both L G (insert L F κ e)).obj x).iso.hom.iso.hom =
      ((both L F κ).obj x).iso.hom.iso.hom := by
  rw [both_glue,both_glue]
  change ((κ.hom.app x.fst).iso.hom.right ≫ e.hom.app _) ≫ G.map x.iso.hom.iso.hom ≫
    (e.inv.app _ ≫ (κ.inv.app x.snd).iso.hom.left) = _
  rw [Category.assoc,← e.hom.naturality_assoc,Iso.hom_inv_id_app_assoc]

/-- 標準比較を挿入して得る合成の自然同型。 -/
def via : multiply Φ ⋙ joinedMap L G (insert L F κ e) ≅
    both L G (insert L F κ e) ⋙ multiply Ψ :=
  comparison L G (insert L F κ e)

end SHIGURE.Transport.Composition
