import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-!
# 構成14.10c　固定部分で指定した理論図式の上の意味図式

## Implementation notes

固定先や同定を全体へ延長する必要がないよう、添字圏を任意に取る。理論図式上の表示を用いて、
各射の基底を固定し、状態の全代数での作用を比較する。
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
/-- 理論図式を固定して表した多項式意味図式。 -/
structure Row (R : Type u) [CommRing R] (B : J ⥤ PolynomialTheory.{u}) where
  /-- 各頂点での可変階数の自然モデル。 -/
  model : ∀ j, NaturalModels R (B.obj j).obj
  /-- 実際の全圏の射。 -/
  act : ∀ {i j : J}, (i ⟶ j) →
    ((⟨B.obj i, model i⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨B.obj j, model j⟩)
  /-- 指定した翻訳の上にある。 -/
  over : ∀ {i j : J} (f : i ⟶ j), (act f).base = B.map f
  /-- 恒等射を保つ。 -/
  unit : ∀ j, act (𝟙 j) = 𝟙 _
  /-- 経路の合成を保つ。 -/
  comp : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l), act (f ≫ g) = act f ≫ act g

variable {B : J ⥤ PolynomialTheory.{u}}

/-- 理論の指定を忘れて元の全圏の図式を読む。 -/
def diagram (X : Row R B) : J ⥤ TotalCategory (polynomialTotalSemantics R) where
  obj j := ⟨_, X.model j⟩
  map f := X.act f
  map_id := X.unit
  map_comp := X.comp

/-- 各頂点の理論と各射の翻訳が指定に合えば、元の図式全体をそのまま表示できる。 -/
theorem display (X : J ⥤ TotalCategory (polynomialTotalSemantics R))
    (h : X ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) = B) :
    ∃ Y : Row R B, diagram Y = X := by
  subst B
  exact ⟨⟨fun j => (X.obj j).fiber, fun f => X.map f, fun _ => rfl,
    X.map_id, X.map_comp⟩, rfl⟩

/-- 指定した理論図式上では、モデルと全代数上の点での作用で図式が決まる。 -/
theorem row_ext {X Y : Row R B} (obj : X.model = Y.model)
    (points : ∀ {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L],
      HEq (PolynomialIndexedPoints.map L (X.act f)) (PolynomialIndexedPoints.map L (Y.act f))) :
    X = Y := by
  cases X with | mk A a ha ua ca =>
  cases Y with | mk C c hc uc cc =>
  change A = C at obj
  subst C
  have e : @a = @c := by
    funext i j f
    apply total_hom_ext ((ha f).trans (hc f).symm)
    intro L _ _
    exact eq_of_heq (points f L)
  subst c
  rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
