import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportComparisonPasting
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportRouteAssociativity

/-! # Coherence of original evaluated routes under three steps -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {V W X Y A B C D : Type*}
  [Category* V] [Category* W] [Category* X] [Category* Y]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {E : V ⥤ A} {E₁ : W ⥤ B} {E₂ : X ⥤ C} {E₃ : Y ⥤ D}
  {L : V ⥤ W} {M : W ⥤ X} {N : X ⥤ Y}
  {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D}
  {LM : V ⥤ X} {MN : W ⥤ Y} {LMN : V ⥤ Y}
  {FG : A ⥤ C} {GH : B ⥤ D} {FGH : A ⥤ D}
  (mid : E₂.FullyFaithful) (last : E₃.FullyFaithful)
  (left : L ⋙ E₁ ≅ E ⋙ F) (middle : M ⋙ E₂ ≅ E₁ ⋙ G) (right : N ⋙ E₃ ≅ E₂ ⋙ H)
  (leftPair : LM ⋙ E₂ ≅ E ⋙ FG) (rightPair : MN ⋙ E₃ ≅ E₁ ⋙ GH)
  (direct : LMN ⋙ E₃ ≅ E ⋙ FGH)
  (pairLeft : F ⋙ G ≅ FG) (pairRight : G ⋙ H ≅ GH)
  (finishLeft : FG ⋙ H ≅ FGH) (finishRight : F ⋙ GH ≅ FGH)

/-- Equal semantic pastings through the two paired routes give equal pastings
of the actual lifted comparisons, including the original reassociation. -/
theorem lift_composition_coherence
    (coherence :
      Functor.isoWhiskerRight pairLeft H ≪≫ finishLeft =
        Functor.associator F G H ≪≫ Functor.isoWhiskerLeft F pairRight ≪≫ finishRight) :
    Functor.isoWhiskerRight (lift mid (paste left middle) leftPair pairLeft) N ≪≫
        lift last (paste leftPair right) direct finishLeft =
      Functor.associator L M N ≪≫
        Functor.isoWhiskerLeft L (lift last (paste middle right) rightPair pairRight) ≪≫
        lift last (paste left rightPair) direct finishRight := by
  rw [lift_whiskerRight mid (paste left middle) leftPair pairLeft last right,
    lift_whiskerLeft last (paste middle right) rightPair pairRight left,
    lift_associator last left middle right,
    lift_trans last (paste (paste left middle) right) (paste leftPair right),
    lift_trans last (paste left (paste middle right)) (paste left rightPair),
    lift_trans last (paste (paste left middle) right) (paste left (paste middle right))]
  exact congrArg (fun e => lift last (paste (paste left middle) right) direct e) coherence

end SHIGURE.SemanticChanges.EvaluatedTransport
