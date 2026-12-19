import Formal.SHIGURE.Part5.Transport.CompositionTransport

/-!
# 定理14.10　経路の合成と自然同型

## Implementation notes

経路の両端で比較を取り、二辺の比較射への自然性を成分で検査する。
同型展開上の輸送は記録、合成された意味射、両者の同定をそれぞれ運ぶ。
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

/-- 第一の始域と第二の終域の比較を使った合成射の比較。 -/
def joinIso : both L F κ ⋙ join Ψ ≅ join Φ ⋙ mapChanges F :=
  NatIso.ofComponents (fun x => Core.isoMk
    (Arrow.isoMk (Arrow.leftFunc.mapIso (κ.hom.app x.fst).iso)
      (Arrow.rightFunc.mapIso (κ.hom.app x.snd).iso) (outer L F κ x))) (by
        intro x y f
        apply Core.hom_ext
        apply Arrow.hom_ext
        · exact congrArg (fun t : (L ⋙ Ψ).obj x.fst ⟶ (Φ ⋙ mapChanges F).obj y.fst =>
            t.iso.hom.left) (κ.hom.naturality f.fst)
        · exact congrArg (fun t : (L ⋙ Ψ).obj x.snd ⟶ (Φ ⋙ mapChanges F).obj y.snd =>
            t.iso.hom.right) (κ.hom.naturality f.snd))

/-- 段階を残した合成後の記録を運ぶ関手。 -/
def joinedMap : Joined Φ ⥤ Joined Ψ :=
  pullbackMap (both L F κ) (mapChanges F) (mapChanges F) (joinIso L F κ) (Iso.refl _)

/-- 各段階を保持する経路族での定理14.10 の自然同型。 -/
def comparison : multiply Φ ⋙ joinedMap L F κ ≅ both L F κ ⋙ multiply Ψ :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _)
    ((joinIso L F κ).symm.app x) (by
      change (join Ψ).map (𝟙 _) ≫ 𝟙 _ =
        ((joinIso L F κ).hom.app x ≫ (mapChanges F).map (𝟙 _) ≫ 𝟙 _) ≫
        (joinIso L F κ).inv.app x
      simp)) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · change (both L F κ).map f ≫ 𝟙 _ = 𝟙 _ ≫ (both L F κ).map f
          rw [Category.id_comp,Category.comp_id]
        · exact (joinIso L F κ).inv.naturality f)

end SHIGURE.Transport.Composition
