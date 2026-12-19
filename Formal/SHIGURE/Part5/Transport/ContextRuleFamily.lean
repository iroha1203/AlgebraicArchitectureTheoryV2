import Formal.SHIGURE.Part5.Transport.ContextModels
import Formal.SHIGURE.Part5.Transport.ContextRecords
import Formal.SHIGURE.Part5.Transport.ContextReading

/-!
# 定理14.10　定義8.1 の規則の族からの接続

## Implementation notes

第8章の意味側の記録輸送に各型の reading を適用する。
両端に共通の意味射の比較から、各底で指定した端点を取り出す。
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
    (one : ∀ a (x : (R a).Data S.outputType),
      (η (𝟙 a)).hom.app x ≫ (T'.unit a).hom.app ((r a).raw.obj x) =
        (r a).raw.map ((T.unit a).hom.app x))
    (two : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType),
      (η (f ≫ g)).hom.app x ≫ (T'.comp f g).hom.app ((r a).raw.obj x) =
        (r c).raw.map ((T.comp f g).hom.app x) ≫ (η g).hom.app ((T.map f).obj x) ≫
          (T'.map g).map ((η f).hom.app x))
    {A : Pseudofunctor (LocallyDiscrete B) Cat.{k,i}}
    {A' : Pseudofunctor (LocallyDiscrete B) Cat.{k',i'}}
    (Φ : FamilyComparison (semanticRuleFamily T) (changeFamily A))
    (Φ' : FamilyComparison (semanticRuleFamily T') (changeFamily A'))
    (p : EndpointChoice)
    (d : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily A))
    (d' : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily A'))
    {E : B ⥤ Type u'} {E' : B ⥤ Type v'} (V : Subfunctor E) (V' : Subfunctor E')
    (F : FamilyComparison A A')
    (κ : ∀ a, (r a).admitted ⋙ Φ'.app a ≅ Φ.app a ⋙ mapChanges (F.app a))
    (δ : ∀ a, (F.app a).core.obj ((d.app a).obj ⟨PUnit.unit⟩) ≅
      (d'.app a).obj ⟨PUnit.unit⟩)
    (j : ∀ a, E.obj a → E'.obj a)

/-- 全記録の擬関手から得る構成8.8 の入力。 -/
def inputs : System B where
  R := semanticRuleFamily T
  invertible a := inferInstanceAs (IsGroupoid (AdmissibleGroupoid (R a) (H a).Q))
  A := A
  Φ := Φ
  p := p
  fixed := d
  E := E
  V := V

/-- 許容記録の比較と意味射の比較を宣言制限・係数変更の定理に渡す。 -/
def indexed :
    Change (inputs (H := H) T Φ p d V) (inputs (H := H') T' Φ' p d' V') where
  r := familyComparison r T T' η one two
  m := models F
  κ a := (r a).endpoint (F.app a) (κ a) p
  δ := δ
  j := j

/-- 横辺が記録に及ぼす作用は元の reading の制限。 -/
theorem indexed_record (a : B) :
    (indexed r T T' η one two Φ Φ' p d d' V V' F κ δ j).r.app a =
      (r a).admitted := rfl

/-- 比較はもとの生記録で指定したものに戻る。 -/
theorem indexed_naturality {a b : B} (f : a ⟶ b) (x : AdmissibleGroupoid (R a) (H a).Q) :
    (((indexed r T T' η one two Φ Φ' p d d' V V' F κ δ j).r.naturality f).hom.app x).hom =
      (η f).hom.app x.obj := rfl

end Reading
end SHIGURE.Transport.Solution
