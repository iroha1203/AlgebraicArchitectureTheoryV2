import Formal.SHIGURE.Part5.Transport.CompatibilityKeep

/-!
# 構成14.10c　同一の原始表示での制限の単位と合成

## Implementation notes

モデルの等式を元の文脈関手から、全射の等式を実際の保持ラベルと座標から得る。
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
variable {C E F : D.ClosedContextFamily}

/-- 元の表示から二段で保持した図式は直接の制限に等しい。 -/
theorem cut_further (h : C ≤ E) (X : Row R (original D)) :
    further D h (cut D E X) = cut D C X := by
  refine row_ext ?_ ?_
  · funext j
    exact congrArg (fun A : NaturalModel R (Selected.theory (C.val j)) ((X.model j).1 ∘ Subtype.val) => (⟨_,A⟩ : NaturalModels R (Selected.theory (C.val j))))
      (ambientModelSelect_contextRestrict (X.model j).2 (h j))
  intro i j f L _ _
  apply heq_of_eq
  funext p
  apply cutPoint_injective D C X j L
  refine Eq.trans ?_ (cut_keep D C X f L p).symm
  exact (congrArg (cutPoint D E X j L) (further_keep D h (cut D E X) f L p)).trans
    (cut_keep D E X f L (furtherPoint D h (cut D E X) i L p))

/-- 同じ宣言へ制限すると全ての辺と同定が保たれる。 -/
theorem further_id (X : Row R (chosenTheory D C)) :
    further D (le_refl C) X = X := by
  refine row_ext ?_ ?_
  · funext j
    change furtherModel D (le_refl C) X j = X.model j
    have a := contextRestrictionFunctor_obj ((le_refl C) j) (X.model j)
    refine a.symm.trans ?_
    exact congrArg (fun f => (Cat.Hom.toFunctor f).obj (X.model j))
      ((contextModelsAt D j R).map_id (Opposite.op C))
  intro i j f L _ _
  apply heq_of_eq
  funext p
  exact further_keep D (le_refl C) X f L p

/-- 三つの閉じた宣言族での二段の制限は合成した包含による制限と一致する。 -/
theorem further_comp (h : C ≤ E) (g : E ≤ F) (X : Row R (chosenTheory D F)) :
    further D h (further D g X) = further D (h.trans g) X := by
  refine row_ext ?_ ?_
  · funext j
    change furtherModel D h (further D g X) j = furtherModel D (h.trans g) X j
    have a := contextRestrictionFunctor_obj (h j) (furtherModel D g X j)
    refine a.symm.trans ?_
    have b : furtherModel D g X j = _ :=
      (contextRestrictionFunctor_obj (g j) (X.model j)).symm
    rw [b]
    refine Eq.trans ?_ (contextRestrictionFunctor_obj ((h.trans g) j) (X.model j))
    exact congrArg (fun f => (Cat.Hom.toFunctor f).obj (X.model j))
      ((contextModelsAt D j R).map_comp (homOfLE g).op (homOfLE h).op).symm
  intro i j f L _ _
  apply heq_of_eq
  funext p
  apply furtherPoint_injective D (h.trans g) X j L
  refine Eq.trans ?_ (further_keep D (h.trans g) X f L p).symm
  exact (congrArg (furtherPoint D g X j L) (further_keep D h (further D g X) f L p)).trans
    (further_keep D g X f L (furtherPoint D h (further D g X) i L p))

end SHIGURE.Transport.Constraint.Compatibility.Supported
