import Formal.SHIGURE.Part5.Transport.ContextChange

/-!
# 設定14.9(4)　意味圏の比較から端点の族へ

## Implementation notes

端点の比較に必要な可逆射だけを取り出す。第8章の modelComparisonFamily
における合成と恒等の標準比較を、元の意味圏の射で計算する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]

namespace Reading

variable {A : Pseudofunctor (LocallyDiscrete B) Cat.{k,i}}
    {A' : Pseudofunctor (LocallyDiscrete B) Cat.{k',i'}}

/-- 意味圏上の比較から、端点の比較と単位・合成の整合を得る。 -/
def models (F : FamilyComparison A A') :
    FamilyComparison (modelComparisonFamily A) (modelComparisonFamily A') where
  app a := (F.app a).core
  naturality f := (F.naturality f).core
  unit a x := by
    apply Core.hom_ext
    change (F.naturality (𝟙 a)).hom.app x.of ≫
      (Cat.Hom.toNatIso (A'.mapId ⟨a⟩)).hom.app ((F.app a).obj x.of) ≫ 𝟙 _ =
      (F.app a).map ((Cat.Hom.toNatIso (A.mapId ⟨a⟩)).hom.app x.of ≫ 𝟙 _)
    simp only [Category.comp_id]
    exact F.unit a x.of
  composition {a _ c} f g x := by
    apply Core.hom_ext
    change (F.naturality (f ≫ g)).hom.app x.of ≫
        (Cat.Hom.toNatIso (A'.mapComp f.toLoc g.toLoc)).hom.app ((F.app a).obj x.of) ≫ 𝟙 _ =
      (F.app c).map ((Cat.Hom.toNatIso (A.mapComp f.toLoc g.toLoc)).hom.app x.of ≫ 𝟙 _) ≫
        (F.naturality g).hom.app ((A.map f.toLoc).toFunctor.obj x.of) ≫
        (A'.map g.toLoc).toFunctor.map ((F.naturality f).hom.app x.of)
    simp only [Category.comp_id]
    exact F.composition f g x.of

/-- 各射において、指定した意味圏の比較がそのまま現れる。 -/
theorem models_app (F : FamilyComparison A A') {a b : B} (f : a ⟶ b)
    (x : (modelComparisonFamily A).obj ⟨a⟩) :
    (((models F).naturality f).hom.app x).iso.hom = (F.naturality f).hom.app x.of := rfl

end Reading
end SHIGURE.Transport.Solution
