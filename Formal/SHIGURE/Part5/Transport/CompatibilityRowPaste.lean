import Formal.SHIGURE.Part5.Transport.CompatibilityIterated
import Formal.SHIGURE.Part5.Transport.CompatibilityRowChange
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Whiskering

/-!
# 構成14.10c　宣言制限の単位・合成と係数変更の交換比較

## Implementation notes

設定14.9(4) の二つの経路を同じ代表族の上で比較する。各段の図式の等式を
自然同型に移して貼り合わせると、元の等式の推移律に対応する。頂点ごとに
任意の同型を選ぶと、この対応も辺の自然性も保証されない。係数変更前の
単位・合成の像には、全圏で実際に作用する係数変更関手を用いる。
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
variable {B : J ⥤ PolynomialTheory.{u}} {X Y Z : Row R B}

/-- 設定14.9(4) で同じ理論図式上の表示の等式を、全圏の図式の標準比較に移す。 -/
def rowIso (e : X = Y) : diagram X ≅ diagram Y :=
  eqToIso (congrArg diagram e)

/-- 標準比較の貼り合わせを表示の等式の合成で計算する補題。 -/
theorem rowIso_trans (e : X = Y) (d : Y = Z) :
    rowIso e ≪≫ rowIso d = rowIso (e.trans d) :=
  eqToIso_trans (congrArg diagram e) (congrArg diagram d)

/-- 表示の等式に環射を作用させた比較は、元の標準比較の係数変更関手による像である。 -/
theorem rowIso_change (b : R →+* S) (e : X = Y) :
    rowIso (congrArg (changeRing b) e) =
      CategoryTheory.Functor.isoWhiskerRight (rowIso e) (totalFunctor b) := by
  subst Y
  exact (CategoryTheory.Functor.isoWhiskerRight_refl (diagram X) (totalFunctor b)).symm

/-- 同じ表示に至る三段と二段の貼り合わせ。 -/
theorem rowIso_paste {L M : Row R B}
    (a : X = Y) (c : Y = Z) (d : Z = L) (p : X = M) (q : M = L) :
    rowIso a ≪≫ rowIso c ≪≫ rowIso d = rowIso p ≪≫ rowIso q := by
  simp only [rowIso_trans]

variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (b : R →+* S) {W V U : D.ClosedContextFamily}

/-- 設定14.9(4) の単位。閉じた宣言族への恒等制限の比較は交換後にも保たれる。 -/
theorem further_change_unit (X : Row R (chosenTheory D U)) :
    rowIso (further_change D b (le_refl U) X) ≪≫ rowIso (further_id D (changeRing b X)) =
      rowIso (congrArg (changeRing b) (further_id D X)) :=
  rowIso_trans (further_change D b (le_refl U) X) (further_id D (changeRing b X))

/-- 設定14.9(4) の合成。閉じた宣言族を二段で制限する各交換の貼り合わせは、
変更前後の合成比較を通して直接の交換に一致する。 -/
theorem further_change_comp (h : W ≤ V) (g : V ≤ U) (X : Row R (chosenTheory D U)) :
    rowIso (further_change D b h (further D g X)) ≪≫
      rowIso (congrArg (further D h) (further_change D b g X)) ≪≫
      rowIso (further_comp D h g (changeRing b X)) =
    rowIso (congrArg (changeRing b) (further_comp D h g X)) ≪≫
      rowIso (further_change D b (h.trans g) X) :=
  rowIso_paste
    (further_change D b h (further D g X))
    (congrArg (further D h) (further_change D b g X))
    (further_comp D h g (changeRing b X))
    (congrArg (changeRing b) (further_comp D h g X))
    (further_change D b (h.trans g) X)

/-- 構成14.10c の元の表示から始めても、最初の制限と再制限の交換比較は
同じ原始表示からの直接の交換比較に貼り合わさる。 -/
theorem cut_change_comp (h : W ≤ V) (X : Row R (original D)) :
    rowIso (further_change D b h (cut D V X)) ≪≫
      rowIso (congrArg (further D h) (cut_change D b V X)) ≪≫
      rowIso (cut_further D h (changeRing b X)) =
    rowIso (congrArg (changeRing b) (cut_further D h X)) ≪≫
      rowIso (cut_change D b W X) :=
  rowIso_paste
    (further_change D b h (cut D V X))
    (congrArg (further D h) (cut_change D b V X))
    (cut_further D h (changeRing b X))
    (congrArg (changeRing b) (cut_further D h X))
    (cut_change D b W X)

end SHIGURE.Transport.Constraint.Compatibility.Supported
