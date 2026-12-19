import Formal.SHIGURE.Part5.Transport.CompatibilityRowPaste
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# 構成14.10c　意味射とその両端における宣言制限の貼り合わせ

## Implementation notes

設定14.9(2)(4) で任意の辺を読む。図式の自然同型から `Arrow.isoOfNatIso` で
可換正方形を取り出し、始域・終域の成分と同時に比較する。両端だけを別々に
計算すると、同じ意味射に対する正方形であることが結論から失われる。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals ContextFamilies

universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported

variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]

/-- 図式の比較の等式から、一つの辺の可換正方形と両端の等式を取り出す補題。 -/
private theorem at_edge {A : Type*} [Category* A] {F G : J ⥤ A} {α β : F ≅ G}
    (f : Arrow J) (e : α = β) :
    Arrow.isoOfNatIso α f = Arrow.isoOfNatIso β f ∧
      α.app f.left = β.app f.left ∧ α.app f.right = β.app f.right := by
  subst β
  exact ⟨rfl, rfl, rfl⟩

/-- 係数変更前の図式の比較を移したものは、意味射と端点の実際の関手像。 -/
theorem rowIso_arrow_change {B : J ⥤ PolynomialTheory.{u}} {X Y : Row R B}
    (b : R →+* S) (p : X = Y) (f : Arrow J) :
    let a := rowIso (congrArg (changeRing b) p)
    Arrow.isoOfNatIso a f = (totalFunctor b).mapArrow.mapIso (Arrow.isoOfNatIso (rowIso p) f) ∧
    a.app f.left = (totalFunctor b).mapIso ((rowIso p).app f.left) ∧
    a.app f.right = (totalFunctor b).mapIso ((rowIso p).app f.right) :=
  at_edge f (rowIso_change b p)

/-- 図式の貼り合わせは辺の正方形と両端の貼り合わせとして読める。 -/
theorem arrow_trans {A : Type*} [Category* A] {F G H : J ⥤ A}
    (a : F ≅ G) (b : G ≅ H) (f : Arrow J) :
    Arrow.isoOfNatIso (a ≪≫ b) f = Arrow.isoOfNatIso a f ≪≫ Arrow.isoOfNatIso b f ∧
      (a ≪≫ b).app f.left = a.app f.left ≪≫ b.app f.left ∧
      (a ≪≫ b).app f.right = a.app f.right ≪≫ b.app f.right :=
  ⟨rfl,rfl,rfl⟩

variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (b : R →+* S) {W V U : D.ClosedContextFamily}

/-- 設定14.9(4) の恒等制限での交換。任意の意味射と両端で単位比較の像を得る。 -/
theorem further_change_unit_arrow (X : Row R (chosenTheory D U)) (f : Arrow J) :
    let a := rowIso (further_change D b (le_refl U) X)
    let c := rowIso (further_id D (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (further_id D X))
    Arrow.isoOfNatIso (a ≪≫ c) f = Arrow.isoOfNatIso (p) f ∧
    (a ≪≫ c).app f.left = (p).app f.left ∧
    (a ≪≫ c).app f.right = (p).app f.right :=
  at_edge f (further_change_unit D b X)

/-- 設定14.9(4) の二段の制限。閉じた宣言族の包含に沿う交換を辺で貼り合わせると、
合成した包含での意味射と始域・終域の交換に一致する。 -/
theorem further_change_comp_arrow (h : W ≤ V) (g : V ≤ U)
    (X : Row R (chosenTheory D U)) (f : Arrow J) :
    let a := rowIso (further_change D b h (further D g X))
    let c := rowIso (congrArg (further D h) (further_change D b g X))
    let d := rowIso (further_comp D h g (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (further_comp D h g X))
    let q := rowIso (further_change D b (h.trans g) X)
    Arrow.isoOfNatIso (a ≪≫ c ≪≫ d) f = Arrow.isoOfNatIso (p ≪≫ q) f ∧
    (a ≪≫ c ≪≫ d).app f.left = (p ≪≫ q).app f.left ∧
    (a ≪≫ c ≪≫ d).app f.right = (p ≪≫ q).app f.right :=
  at_edge f (further_change_comp D b h g X)

/-- 構成14.10c の元の表示から再制限する場合も、任意の意味射で貼り合わせた
可換正方形と両端の比較は直接制限における比較に一致する。 -/
theorem cut_change_comp_arrow (h : W ≤ V) (X : Row R (original D)) (f : Arrow J) :
    let a := rowIso (further_change D b h (cut D V X))
    let c := rowIso (congrArg (further D h) (cut_change D b V X))
    let d := rowIso (cut_further D h (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (cut_further D h X))
    let q := rowIso (cut_change D b W X)
    Arrow.isoOfNatIso (a ≪≫ c ≪≫ d) f = Arrow.isoOfNatIso (p ≪≫ q) f ∧
    (a ≪≫ c ≪≫ d).app f.left = (p ≪≫ q).app f.left ∧
    (a ≪≫ c ≪≫ d).app f.right = (p ≪≫ q).app f.right :=
  at_edge f (cut_change_comp D b h X)

end SHIGURE.Transport.Constraint.Compatibility.Supported
