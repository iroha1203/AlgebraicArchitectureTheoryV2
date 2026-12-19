import Formal.SHIGURE.Part5.Transport.ContextAlong
import Formal.SHIGURE.Part5.Transport.ContextRuleFamily

/-!
# 定理14.10　原始型の比較から解族の入力へ

## Implementation notes

全型で選んだ比較のうち出力型のものを Reading.indexed に渡す。
生記録に制限し直した成分は元の比較に戻る。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe b h u v w z
noncomputable section
namespace SHIGURE.Transport.Solution
universe i k i' k' u' v'
namespace Grid

variable {B : Type b} [Category.{h} B] {S : RuleShape.{u}} {W : Witness S}
    {R R' : B → RuleData.{u,v} S}
    [∀ a i, Groupoid.{w} ((R a).Data i)] [∀ a i, Groupoid.{w} ((R' a).Data i)]
    [∀ a i, Groupoid.{w} ((R a).Parameter i)] [∀ a i, Groupoid.{w} ((R' a).Parameter i)]
    {H : ∀ a, Rules.{u,v,w,z} (R a) W} {H' : ∀ a, Rules.{u,v,w,z} (R' a) W}
    {U : Vertical H} {V : Vertical H'} (G : Grid U V)
    {A : Pseudofunctor (LocallyDiscrete B) Cat.{k,i}}
    {A' : Pseudofunctor (LocallyDiscrete B) Cat.{k',i'}}
    (Φ : FamilyComparison (semanticRuleFamily U.records) (changeFamily A))
    (Φ' : FamilyComparison (semanticRuleFamily V.records) (changeFamily A'))
    (p : EndpointChoice)
    (d : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily A))
    (d' : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily A'))
    {E : B ⥤ Type u'} {E' : B ⥤ Type v'} (P : Subfunctor E) (P' : Subfunctor E')
    (F : FamilyComparison A A')
    (κ : ∀ a, (G.across a).read.admitted ⋙ Φ'.app a ≅ Φ.app a ⋙ mapChanges (F.app a))
    (δ : ∀ a, (F.app a).core.obj ((d.app a).obj ⟨PUnit.unit⟩) ≅
      (d'.app a).obj ⟨PUnit.unit⟩)
    (j : ∀ a, E.obj a → E'.obj a)

/-- 全原始作用から両端の解族に使う比較の入力を作る。 -/
def change :
    Change (Reading.inputs (H := H) U.records Φ p d P)
      (Reading.inputs (H := H') V.records Φ' p d' P') :=
  Reading.indexed (fun a => (G.across a).read) U.records V.records
    (G.types S.outputType).η (G.types S.outputType).one (G.types S.outputType).two
    Φ Φ' p d d' P P' F κ δ j

/-- 解族の構成に使う許容記録の比較は全型の指定比較の出力成分。 -/
theorem change_output {a b : B} (f : a ⟶ b) (x : AdmissibleGroupoid (R a) (H a).Q) :
    (((G.change Φ Φ' p d d' P P' F κ δ j).r.naturality f).hom.app x).hom =
      ((G.types S.outputType).η f).hom.app x.obj := rfl

end Grid
end SHIGURE.Transport.Solution
