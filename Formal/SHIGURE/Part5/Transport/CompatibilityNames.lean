import Formal.SHIGURE.Part5.Transport.CompatibilityNaming
import Formal.SHIGURE.Part5.Transport.CompatibilityCut

/-!
# 構成14.10c　同定の表示と宣言の名前

## Implementation notes

全頂点で法則を必須とする標準の表示を使う。第8章の元の理論に適用すると、選択した原始表示に一致する。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
section
variable {A : Type*} [Category A] {F : A → A} (e : ∀ a, a ≅ F a)

/-- 各対象の表示を替える関手。 -/
def reframe : A ⥤ A where
  obj := F
  map {X Y} f := (e X).inv ≫ f ≫ (e Y).hom
  map_id X := by rw [Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- 各表示への同型は与えた全ての射に自然。 -/
def reframeIso : 𝟭 A ≅ reframe e :=
  NatIso.ofComponents e (by
    intro X Y f
    change f ≫ (e Y).hom = (e X).hom ≫ (e X).inv ≫ f ≫ (e Y).hom
    rw [Iso.hom_inv_id_assoc])
end

/-- 必須名を付け、同じ頂点の同型で状態射を移す。 -/
def byName (R : Type u) [CommRing R] :
    TotalCategory (polynomialTotalSemantics R) ⥤ TotalCategory (polynomialTotalSemantics R) :=
  reframe (F := named) naming

/-- どの図式でも全ての同定に自然な表示変更。 -/
def byNameIso (R : Type u) [CommRing R] :
    𝟭 (TotalCategory (polynomialTotalSemantics R)) ≅ byName R :=
  reframeIso (F := named) naming

/-- 第8章の頂点の原始表示はこの必須名の付与で得られる。 -/
theorem vertex {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
    (x : SemanticDiagram P R) (v : P.shape.Vertex) :
    presentation (diagramTotalModel x v).base = diagramPresentation P v := rfl

/-- 第8章の元の状態も必須法則の名前だけ変更される。 -/
theorem vertex_model {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
    (x : SemanticDiagram P R) (v : P.shape.Vertex) :
    (named (diagramTotalModel x v)).fiber.2 = diagramAmbientModel x v := rfl

variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (X : J ⥤ TotalCategory (polynomialTotalSemantics R))
  (h : (X ⋙ byName R) ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) =
    original D)

/-- 指定した代表が実際の翻訳を表示すれば、一つの固定図式として宣言制限できる。 -/
def present := (display (X ⋙ byName R) h).choose

/-- 表示の選択で同定や状態射は変わらない。 -/
theorem present_diagram : diagram (present D X h) = X ⋙ byName R :=
  (display (X ⋙ byName R) h).choose_spec

/-- 名前の付与で移動した図式に元の図式を結び直す。 -/
def presentIso : X ≅ diagram (present D X h) :=
  CategoryTheory.Functor.isoWhiskerLeft X (byNameIso R) ≪≫ (eqToIso (present_diagram D X h)).symm

end SHIGURE.Transport.Constraint.Compatibility.Supported
