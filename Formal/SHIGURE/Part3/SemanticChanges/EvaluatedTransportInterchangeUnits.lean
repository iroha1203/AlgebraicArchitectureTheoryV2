import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportComparisonPasting
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportRouteUnits

/-! # Reflecting both unit pastings of the original interchange -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E₀ : X ⥤ A} {E₁ : Y ⥤ B}
  {L : X ⥤ Y} {M : Y ⥤ Y} {N : X ⥤ X}
  {F : A ⥤ B} {G : B ⥤ B} {H : A ⥤ A}
  (source : E₀.FullyFaithful) (target : E₁.FullyFaithful)
  (route : L ⋙ E₁ ≅ E₀ ⋙ F) (lower : M ⋙ E₁ ≅ E₁ ⋙ G) (upper : N ⋙ E₀ ≅ E₀ ⋙ H)
  (unitLower : G ≅ 𝟭 B) (unitUpper : H ≅ 𝟭 A)

/-- An interchange from the right unit route to the left unit route retains the original unitor pasting. -/
theorem lift_interchange_right_unit (interchange : F ⋙ G ≅ H ⋙ F)
    (coherence :
      Functor.isoWhiskerLeft F unitLower ≪≫ Functor.rightUnitor F =
        interchange ≪≫ (Functor.isoWhiskerRight unitUpper F ≪≫ Functor.leftUnitor F)) :
    Functor.isoWhiskerLeft L (lift target lower (unit E₁) unitLower) ≪≫ Functor.rightUnitor L =
      lift target (paste route lower) (paste upper route) interchange ≪≫
        (Functor.isoWhiskerRight (lift source upper (unit E₀) unitUpper) L ≪≫ Functor.leftUnitor L) := by
  rw [lift_whiskerLeft target lower (unit E₁) unitLower route,
    lift_whiskerRight source upper (unit E₀) unitUpper target route,
    lift_rightUnitor target route,
    lift_leftUnitor target route,
    lift_trans target (paste route lower) (paste route (unit E₁)),
    lift_trans target (paste upper route) (paste (unit E₀) route),
    lift_trans target (paste route lower) (paste upper route)]
  exact congrArg (lift target (paste route lower) route) coherence

/-- An interchange from the left unit route to the right unit route retains the original unitor pasting. -/
theorem lift_interchange_left_unit (interchange : H ⋙ F ≅ F ⋙ G)
    (coherence :
      Functor.isoWhiskerRight unitUpper F ≪≫ Functor.leftUnitor F =
        interchange ≪≫ (Functor.isoWhiskerLeft F unitLower ≪≫ Functor.rightUnitor F)) :
    Functor.isoWhiskerRight (lift source upper (unit E₀) unitUpper) L ≪≫ Functor.leftUnitor L =
      lift target (paste upper route) (paste route lower) interchange ≪≫
        (Functor.isoWhiskerLeft L (lift target lower (unit E₁) unitLower) ≪≫ Functor.rightUnitor L) := by
  rw [lift_whiskerRight source upper (unit E₀) unitUpper target route,
    lift_whiskerLeft target lower (unit E₁) unitLower route,
    lift_leftUnitor target route,
    lift_rightUnitor target route,
    lift_trans target (paste upper route) (paste (unit E₀) route),
    lift_trans target (paste route lower) (paste route (unit E₁)),
    lift_trans target (paste upper route) (paste route lower)]
  exact congrArg (lift target (paste upper route) route) coherence

end SHIGURE.SemanticChanges.EvaluatedTransport
