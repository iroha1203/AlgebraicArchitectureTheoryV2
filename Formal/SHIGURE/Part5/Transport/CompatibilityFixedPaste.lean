import Formal.SHIGURE.Part5.Transport.CompatibilityRowPaste
import Formal.SHIGURE.Part5.Transport.CompatibilityAcross

/-!
# 構成14.10c　固定先と固定同定での交換の貼り合わせ

## Implementation notes

同定とその逆を含む同一の代表族で、二つの経路を両側に作用させて比較する。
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
variable {K : Type v} [Category.{w} K] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} (Sides K))
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
open CategoryTheory.Functor
/-- 図式全体で一致する比較は、同定の両側に違う経路を使っても可換する。 -/
theorem across_paste {A : Type*} [Category A] {F G : Sides K ⥤ A}
    {a c : F ≅ G} (e : a = c) :
    across F ≪≫ isoWhiskerLeft (side true) a =
      isoWhiskerLeft (side false) c ≪≫ across G := by
  subst c
  exact across_natural a

variable (b : R →+* S) {W V U : D.ClosedContextFamily}

/-- 固定同定上の恒等制限とその係数変更。 -/
theorem fixed_unit (X : Row R (chosenTheory D U)) :
    let a := rowIso (further_change D b (le_refl U) X) ≪≫
      rowIso (further_id D (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (further_id D X))
    across (diagram (changeRing b (further D (le_refl U) X))) ≪≫ isoWhiskerLeft (side true) a =
      isoWhiskerLeft (side false) p ≪≫ across (diagram (changeRing b X)) :=
  across_paste (further_change_unit D b X)

/-- 固定同定上で、二段の制限の交換を貼った比較と直接の交換との可換性。 -/
theorem fixed_comp (h : W ≤ V) (g : V ≤ U) (X : Row R (chosenTheory D U)) :
    let a := rowIso (further_change D b h (further D g X)) ≪≫
      rowIso (congrArg (further D h) (further_change D b g X)) ≪≫
      rowIso (further_comp D h g (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (further_comp D h g X)) ≪≫
      rowIso (further_change D b (h.trans g) X)
    across (diagram (changeRing b (further D h (further D g X)))) ≪≫ isoWhiskerLeft (side true) a =
      isoWhiskerLeft (side false) p ≪≫ across (diagram (further D (h.trans g) (changeRing b X))) :=
  across_paste (further_change_comp D b h g X)

/-- 元の表示からの二段の制限と係数変更を、固定部分だけの同定で比較する。 -/
theorem fixed_cut (h : W ≤ V) (X : Row R (original D)) :
    let a := rowIso (further_change D b h (cut D V X)) ≪≫
      rowIso (congrArg (further D h) (cut_change D b V X)) ≪≫
      rowIso (cut_further D h (changeRing b X))
    let p := rowIso (congrArg (changeRing b) (cut_further D h X)) ≪≫
      rowIso (cut_change D b W X)
    across (diagram (changeRing b (further D h (cut D V X)))) ≪≫ isoWhiskerLeft (side true) a =
      isoWhiskerLeft (side false) p ≪≫ across (diagram (cut D W (changeRing b X))) :=
  across_paste (cut_change_comp D b h X)

end SHIGURE.Transport.Constraint.Compatibility.Supported
