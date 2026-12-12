import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeCoherence

/-! # Reflecting the coefficient composition law through evaluation

The same ContextTowerLaw is used on the two sides. The evaluation
squares include both towers of coefficient actions and
all three restrictions.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges.EvaluatedTransport

variable {X₀ X₁ X₂ Y₀ Y₁ Y₂ A₀ A₁ A₂ B₀ B₁ B₂ : Type*}
  [Category* X₀] [Category* X₁] [Category* X₂] [Category* Y₀] [Category* Y₁] [Category* Y₂]
  [Category* A₀] [Category* A₁] [Category* A₂] [Category* B₀] [Category* B₁] [Category* B₂]
  {E₀ : X₀ ⥤ A₀} {E₁ : X₁ ⥤ A₁} {E₂ : X₂ ⥤ A₂}
  {F₀ : Y₀ ⥤ B₀} {F₁ : Y₁ ⥤ B₁} {F₂ : Y₂ ⥤ B₂}
  {L₀ : X₀ ⥤ Y₀} {L₁ : X₁ ⥤ Y₁} {L₂ : X₂ ⥤ Y₂}
  {M₁ : X₀ ⥤ X₁} {M₂ : X₁ ⥤ X₂} {M : X₀ ⥤ X₂}
  {N₁ : Y₀ ⥤ Y₁} {N₂ : Y₁ ⥤ Y₂} {N : Y₀ ⥤ Y₂}
  {l₀ : A₀ ⥤ B₀} {l₁ : A₁ ⥤ B₁} {l₂ : A₂ ⥤ B₂}
  {m₁ : A₀ ⥤ A₁} {m₂ : A₁ ⥤ A₂} {m : A₀ ⥤ A₂}
  {n₁ : B₀ ⥤ B₁} {n₂ : B₁ ⥤ B₂} {n : B₀ ⥤ B₂}
  (upperTarget : E₂.FullyFaithful) (middleTarget : F₁.FullyFaithful) (target : F₂.FullyFaithful)
  (left : L₀ ⋙ F₀ ≅ E₀ ⋙ l₀) (middle : L₁ ⋙ F₁ ≅ E₁ ⋙ l₁) (right : L₂ ⋙ F₂ ≅ E₂ ⋙ l₂)
  (upperFirst : M₁ ⋙ E₁ ≅ E₀ ⋙ m₁) (upperSecond : M₂ ⋙ E₂ ≅ E₁ ⋙ m₂)
  (upperComposite : M ⋙ E₂ ≅ E₀ ⋙ m)
  (lowerFirst : N₁ ⋙ F₁ ≅ F₀ ⋙ n₁) (lowerSecond : N₂ ⋙ F₂ ≅ F₁ ⋙ n₂)
  (lowerComposite : N ⋙ F₂ ≅ F₀ ⋙ n)
  {compUpper : m₁ ⋙ m₂ ≅ m} {compLower : n₁ ⋙ n₂ ≅ n}
  {a : l₀ ⋙ n₁ ≅ m₁ ⋙ l₁} {b : l₁ ⋙ n₂ ≅ m₂ ⋙ l₂} {c : l₀ ⋙ n ≅ m ⋙ l₂}

/-- Theorem 7.7. Reflect the composition law of Theorem 7.6 through
the evaluations at the middle and final coefficient objects. -/
theorem ContextTowerLaw.reflect (law : ContextTowerLaw l₀ l₁ l₂ a b c compUpper compLower) :
    ContextTowerLaw L₀ L₁ L₂
      (lift middleTarget (paste left lowerFirst) (paste upperFirst middle) a)
      (lift target (paste middle lowerSecond) (paste upperSecond right) b)
      (lift target (paste left lowerComposite) (paste upperComposite right) c)
      (lift upperTarget (paste upperFirst upperSecond) upperComposite compUpper)
      (lift target (paste lowerFirst lowerSecond) lowerComposite compLower) := by
  have pasted := lift_interchange_lower_first upperTarget middleTarget target left middle right
    upperFirst upperSecond upperComposite lowerFirst lowerSecond lowerComposite
    compUpper compLower a b c (by
      apply Iso.ext
      apply NatTrans.ext
      funext x
      simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
        Functor.id_obj, Functor.comp_obj, Category.id_comp, Category.comp_id] using law x)
  intro x
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Functor.id_obj, Functor.comp_obj, Category.id_comp, Category.comp_id] using
    congrArg (fun e => e.hom.app x) pasted

end SHIGURE.PolynomialRealizations.FixedShared
