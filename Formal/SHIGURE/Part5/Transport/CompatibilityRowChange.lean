import Formal.SHIGURE.Part5.Transport.CompatibilityKeep

/-!
# 構成14.10c　係数変更と二種類の宣言制限

## Implementation notes

自然モデルは第3部の基底変更公式で比較する。各射は係数を制限して同一の保持点で比較する。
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
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
/-- 原始表示からの制限と係数変更の交換は全ての辺を含む。 -/
theorem cut_change (b : R →+* S) (C : D.ClosedContextFamily)
    (X : Row R (original D)) :
    changeRing b (cut D C X) = cut D C (changeRing b X) := by
  refine row_ext ?_ ?_
  · funext j
    exact congrArg (fun A : NaturalModel S (Selected.theory (C.val j))
        ((X.model j).1 ∘ Subtype.val) =>
      (⟨_,A⟩ : NaturalModels S (Selected.theory (C.val j))))
      (ambientModelSelect_baseChange (X.model j).2 b (C.val j))
  intro i j f L _ _
  apply heq_of_eq
  funext p
  apply cutPoint_injective D C (changeRing b X) j L
  refine Eq.trans ?_ (cut_keep D C (changeRing b X) f L p).symm
  letI : Algebra R L := Algebra.compHom L b
  exact (congrArg (cutPoint D C X j L)
      (congrFun (totalFunctor_points b L ((cut D C X).act f)) p)).trans
    ((cut_keep D C X f L p).trans
      (congrFun (totalFunctor_points b L (X.act f)) (cutPoint D C X i L p)).symm)

/-- 閉じた宣言族どうしの制限と係数変更の交換は全ての辺を含む。 -/
theorem further_change (b : R →+* S) {C E : D.ClosedContextFamily} (h : C ≤ E)
    (X : Row R (chosenTheory D E)) :
    changeRing b (further D h X) = further D h (changeRing b X) := by
  refine row_ext ?_ ?_
  · funext j
    exact congrArg (fun A : NaturalModel S (Selected.theory (C.val j))
        ((X.model j).1 ∘ (Selected.namesOfLE (h j)).onSort) =>
      (⟨_,A⟩ : NaturalModels S (Selected.theory (C.val j))))
      (NaturalModel.contextRestrict_baseChange (h j) (X.model j).2 b)
  intro i j f L _ _
  apply heq_of_eq
  funext p
  apply furtherPoint_injective D h (changeRing b X) j L
  refine Eq.trans ?_ (further_keep D h (changeRing b X) f L p).symm
  letI : Algebra R L := Algebra.compHom L b
  exact (congrArg (furtherPoint D h X j L)
      (congrFun (totalFunctor_points b L ((further D h X).act f)) p)).trans
    ((further_keep D h X f L p).trans
      (congrFun (totalFunctor_points b L (X.act f)) (furtherPoint D h X i L p)).symm)

end SHIGURE.Transport.Constraint.Compatibility.Supported
