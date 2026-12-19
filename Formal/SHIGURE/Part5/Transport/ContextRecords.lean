import Formal.SHIGURE.Part5.Transport.ContextSystem
import Formal.SHIGURE.Part5.Transport.SolutionAdmissible

/-!
# 設定14.9(4)　全比較から許容記録への制限

## Implementation notes

第8章の RuleRecordTransport に対し、横方向に Reading を与える。
生記録上での自然同型と単位・合成の式から、意味側の許容記録について
第8章の FamilyComparison を構成する。構文による生成の完全性は不要である。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]
open SHIGURE.SemanticChanges
universe z
namespace Reading

variable {S : RuleShape.{u}} {W : Witness S}
    {R R' : B → RuleData.{u,v} S}
    [∀ a, Groupoid.{w} ((R a).Data S.outputType)]
    [∀ a, Groupoid.{w} ((R' a).Data S.outputType)]
    {H : ∀ a, Rules.{u,v,w,z} (R a) W} {H' : ∀ a, Rules.{u,v,w,z} (R' a) W}
    (r : ∀ a, Reading (H a) (H' a))
    (T : RuleRecordTransport (R := R) (fun a => (H a).Q))
    (T' : RuleRecordTransport (R := R') (fun a => (H' a).Q))
    (η : ∀ {a b : B} (f : a ⟶ b), T.map f ⋙ (r b).raw ≅ (r a).raw ⋙ T'.map f)

/-- 全記録での比較を独立に許容された記録に制限する。 -/
def restrictIso {a b : B} (f : a ⟶ b) :
    ((semanticRuleFamily T).map f.toLoc).toFunctor ⋙
        (r b).admitted ≅
      (r a).admitted ⋙
        ((semanticRuleFamily T').map f.toLoc).toFunctor :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _ ((η f).app x.obj)) (by
    intro x y g
    apply ObjectProperty.hom_ext
    exact (η f).hom.naturality g.hom)

/-- 設定14.9(4) の単位と合成の原始条件を許容記録に制限する。 -/
def familyComparison
    (one : ∀ a (x : (R a).Data S.outputType),
      (η (𝟙 a)).hom.app x ≫ (T'.unit a).hom.app ((r a).raw.obj x) =
        (r a).raw.map ((T.unit a).hom.app x))
    (two : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType),
      (η (f ≫ g)).hom.app x ≫ (T'.comp f g).hom.app ((r a).raw.obj x) =
        (r c).raw.map ((T.comp f g).hom.app x) ≫ (η g).hom.app ((T.map f).obj x) ≫
          (T'.map g).map ((η f).hom.app x)) :
    FamilyComparison (semanticRuleFamily T)
      (semanticRuleFamily T') where
  app a := (r a).admitted
  naturality f := restrictIso r T T' η f
  unit a x := by
    apply ObjectProperty.hom_ext
    exact one a x.obj
  composition f g x := by
    apply ObjectProperty.hom_ext
    exact two f g x.obj

end Reading
end SHIGURE.Transport.Solution
