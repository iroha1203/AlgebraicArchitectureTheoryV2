import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportComparisonInverse
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportRouteAssociativity

/-! # Reflecting both directions of a two-cell interchange pasting -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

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
  (compUpper : m₁ ⋙ m₂ ≅ m) (compLower : n₁ ⋙ n₂ ≅ n)

/-- The original lower route and the upper route agree after reflecting both interchange cells. -/
theorem lift_interchange_lower_first
    (crossFirst : l₀ ⋙ n₁ ≅ m₁ ⋙ l₁) (crossSecond : l₁ ⋙ n₂ ≅ m₂ ⋙ l₂)
    (crossComposite : l₀ ⋙ n ≅ m ⋙ l₂)
    (coherence :
      (Functor.associator l₀ n₁ n₂ ≪≫ (Functor.isoWhiskerLeft l₀ compLower ≪≫ crossComposite)) =
      (Functor.isoWhiskerRight crossFirst n₂ ≪≫ (Functor.associator m₁ l₁ n₂ ≪≫
        (Functor.isoWhiskerLeft m₁ crossSecond ≪≫
          ((Functor.associator m₁ m₂ l₂).symm ≪≫ Functor.isoWhiskerRight compUpper l₂))))) :
    (Functor.associator L₀ N₁ N₂ ≪≫
      (Functor.isoWhiskerLeft L₀ (lift target (paste lowerFirst lowerSecond) lowerComposite compLower) ≪≫
        lift target (paste left lowerComposite) (paste upperComposite right) crossComposite)) =
    (Functor.isoWhiskerRight (lift middleTarget (paste left lowerFirst) (paste upperFirst middle) crossFirst) N₂ ≪≫
      (Functor.associator M₁ L₁ N₂ ≪≫
        (Functor.isoWhiskerLeft M₁ (lift target (paste middle lowerSecond) (paste upperSecond right) crossSecond) ≪≫
          ((Functor.associator M₁ M₂ L₂).symm ≪≫
            Functor.isoWhiskerRight (lift upperTarget (paste upperFirst upperSecond) upperComposite compUpper) L₂)))) := by
  rw [lift_associator target left lowerFirst lowerSecond,
    lift_associator target upperFirst middle lowerSecond,
    lift_associator target upperFirst upperSecond right,
    lift_symm,
    lift_whiskerLeft target (paste lowerFirst lowerSecond) lowerComposite compLower left,
    lift_whiskerLeft target (paste middle lowerSecond) (paste upperSecond right) crossSecond upperFirst,
    lift_whiskerRight middleTarget (paste left lowerFirst) (paste upperFirst middle) crossFirst target lowerSecond,
    lift_whiskerRight upperTarget (paste upperFirst upperSecond) upperComposite compUpper target right,
    lift_trans target (paste left (paste lowerFirst lowerSecond)) (paste left lowerComposite),
    lift_trans target (paste (paste left lowerFirst) lowerSecond) (paste left (paste lowerFirst lowerSecond)),
    lift_trans target (paste upperFirst (paste upperSecond right)) (paste (paste upperFirst upperSecond) right),
    lift_trans target (paste upperFirst (paste middle lowerSecond)) (paste upperFirst (paste upperSecond right)),
    lift_trans target (paste (paste upperFirst middle) lowerSecond) (paste upperFirst (paste middle lowerSecond)),
    lift_trans target (paste (paste left lowerFirst) lowerSecond) (paste (paste upperFirst middle) lowerSecond)]
  exact congrArg (lift target (paste (paste left lowerFirst) lowerSecond) (paste upperComposite right)) coherence

/-- The original upper route and the lower route agree after reflecting both reverse-direction interchange cells. -/
theorem lift_interchange_upper_first
    (crossFirst : m₁ ⋙ l₁ ≅ l₀ ⋙ n₁) (crossSecond : m₂ ⋙ l₂ ≅ l₁ ⋙ n₂)
    (crossComposite : m ⋙ l₂ ≅ l₀ ⋙ n)
    (coherence :
      (Functor.isoWhiskerRight compUpper l₂ ≪≫ crossComposite) =
      (Functor.associator m₁ m₂ l₂ ≪≫ (Functor.isoWhiskerLeft m₁ crossSecond ≪≫
        ((Functor.associator m₁ l₁ n₂).symm ≪≫ (Functor.isoWhiskerRight crossFirst n₂ ≪≫
          (Functor.associator l₀ n₁ n₂ ≪≫ Functor.isoWhiskerLeft l₀ compLower)))))) :
    (Functor.isoWhiskerRight (lift upperTarget (paste upperFirst upperSecond) upperComposite compUpper) L₂ ≪≫
      lift target (paste upperComposite right) (paste left lowerComposite) crossComposite) =
    (Functor.associator M₁ M₂ L₂ ≪≫
      (Functor.isoWhiskerLeft M₁ (lift target (paste upperSecond right) (paste middle lowerSecond) crossSecond) ≪≫
        ((Functor.associator M₁ L₁ N₂).symm ≪≫
          (Functor.isoWhiskerRight (lift middleTarget (paste upperFirst middle) (paste left lowerFirst) crossFirst) N₂ ≪≫
            (Functor.associator L₀ N₁ N₂ ≪≫
              Functor.isoWhiskerLeft L₀ (lift target (paste lowerFirst lowerSecond) lowerComposite compLower)))))) := by
  rw [lift_associator target upperFirst upperSecond right,
    lift_associator target upperFirst middle lowerSecond,
    lift_associator target left lowerFirst lowerSecond,
    lift_symm,
    lift_whiskerRight upperTarget (paste upperFirst upperSecond) upperComposite compUpper target right,
    lift_whiskerLeft target (paste upperSecond right) (paste middle lowerSecond) crossSecond upperFirst,
    lift_whiskerRight middleTarget (paste upperFirst middle) (paste left lowerFirst) crossFirst target lowerSecond,
    lift_whiskerLeft target (paste lowerFirst lowerSecond) lowerComposite compLower left,
    lift_trans target (paste (paste upperFirst upperSecond) right) (paste upperComposite right),
    lift_trans target (paste (paste left lowerFirst) lowerSecond) (paste left (paste lowerFirst lowerSecond)),
    lift_trans target (paste (paste upperFirst middle) lowerSecond) (paste (paste left lowerFirst) lowerSecond),
    lift_trans target (paste upperFirst (paste middle lowerSecond)) (paste (paste upperFirst middle) lowerSecond),
    lift_trans target (paste upperFirst (paste upperSecond right)) (paste upperFirst (paste middle lowerSecond)),
    lift_trans target (paste (paste upperFirst upperSecond) right) (paste upperFirst (paste upperSecond right))]
  exact congrArg (lift target (paste (paste upperFirst upperSecond) right) (paste left lowerComposite)) coherence

end SHIGURE.SemanticChanges.EvaluatedTransport
