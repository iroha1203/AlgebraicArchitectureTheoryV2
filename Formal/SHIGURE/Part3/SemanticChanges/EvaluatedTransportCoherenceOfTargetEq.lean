import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCompositionCoherence
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportRouteUnits

/-! # Reflect native coherence while retaining the original endpoint transport -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

section Composition
variable {V W X Y A B C D : Type*}
  [Category* V] [Category* W] [Category* X] [Category* Y]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {E : V ⥤ A} {E₁ : W ⥤ B} {E₂ : X ⥤ C} {E₃ : Y ⥤ D}
  {L : V ⥤ W} {M : W ⥤ X} {N : X ⥤ Y} {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D}
  {LM : V ⥤ X} {MN : W ⥤ Y} {FG : A ⥤ C} {GH : B ⥤ D}
  {T T' : V ⥤ Y} {D₁ D₂ : A ⥤ D}

/-- Reflect the actual native three-step equation, including the transport
between the two names of the composite target. -/
theorem lift_composition_coherence_of_target_eq
    (mid : E₂.FullyFaithful) (last : E₃.FullyFaithful)
    (left : L ⋙ E₁ ≅ E ⋙ F) (middle : M ⋙ E₂ ≅ E₁ ⋙ G) (right : N ⋙ E₃ ≅ E₂ ⋙ H)
    (leftPair : LM ⋙ E₂ ≅ E ⋙ FG) (rightPair : MN ⋙ E₃ ≅ E₁ ⋙ GH)
    (direct : T ⋙ E₃ ≅ E ⋙ D₁) (direct' : T' ⋙ E₃ ≅ E ⋙ D₂)
    (rawSame : T = T') (nativeSame : D₁ = D₂) (evaluationSame : HEq direct direct')
    (pairLeft : F ⋙ G ≅ FG) (pairRight : G ⋙ H ≅ GH)
    (finishLeft : FG ⋙ H ≅ D₁) (finishRight : F ⋙ GH ≅ D₂)
    (coherence : (Functor.isoWhiskerRight pairLeft H ≪≫ finishLeft) ≪≫ eqToIso nativeSame =
      Functor.associator F G H ≪≫ (Functor.isoWhiskerLeft F pairRight ≪≫ finishRight)) :
    (Functor.isoWhiskerRight (lift mid (paste left middle) leftPair pairLeft) N ≪≫
        lift last (paste leftPair right) direct finishLeft) ≪≫ eqToIso rawSame =
      Functor.associator L M N ≪≫
        (Functor.isoWhiskerLeft L (lift last (paste middle right) rightPair pairRight) ≪≫
          lift last (paste left rightPair) direct' finishRight) := by
  subst T'
  subst D₂
  have h : direct = direct' := eq_of_heq evaluationSame
  subst direct'
  simpa only [eqToIso_refl, Iso.trans_refl] using
    lift_composition_coherence mid last left middle right leftPair rightPair direct
      pairLeft pairRight finishLeft finishRight (by
        simpa only [eqToIso_refl, Iso.trans_refl] using coherence)

end Composition

section Units
variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E : X ⥤ A} {E' : Y ⥤ B} {L L' : X ⥤ Y} {F F' : A ⥤ B}

/-- Reflect the left unit while keeping the original base unit transport. -/
theorem lift_left_unit_coherence_of_target_eq
    {I : X ⥤ X} {J : A ⥤ A}
    (source : E.FullyFaithful) (target : E'.FullyFaithful)
    (unitSquare : I ⋙ E ≅ E ⋙ J) (square : L ⋙ E' ≅ E ⋙ F)
    (direct : L' ⋙ E' ≅ E ⋙ F')
    (rawSame : L' = L) (nativeSame : F' = F) (evaluationSame : HEq direct square)
    (nativeUnit : J ≅ 𝟭 A) (nativeTower : J ⋙ F ≅ F')
    (coherence : nativeTower ≪≫ eqToIso nativeSame =
      Functor.isoWhiskerRight nativeUnit F ≪≫ Functor.leftUnitor F) :
    lift target (paste unitSquare square) direct nativeTower ≪≫ eqToIso rawSame =
      Functor.isoWhiskerRight (lift source unitSquare (unit E) nativeUnit) L ≪≫
        Functor.leftUnitor L := by
  subst L'
  subst F'
  have h : direct = square := eq_of_heq evaluationSame
  subst direct
  simp only [eqToIso_refl, Iso.trans_refl] at coherence ⊢
  rw [lift_whiskerRight source _ _ _ target square, lift_leftUnitor target square, lift_trans]
  rw [coherence]

/-- Reflect the right unit while keeping the original base unit transport. -/
theorem lift_right_unit_coherence_of_target_eq
    {I : Y ⥤ Y} {J : B ⥤ B}
    (target : E'.FullyFaithful)
    (square : L ⋙ E' ≅ E ⋙ F) (unitSquare : I ⋙ E' ≅ E' ⋙ J)
    (direct : L' ⋙ E' ≅ E ⋙ F')
    (rawSame : L' = L) (nativeSame : F' = F) (evaluationSame : HEq direct square)
    (nativeUnit : J ≅ 𝟭 B) (nativeTower : F ⋙ J ≅ F')
    (coherence : nativeTower ≪≫ eqToIso nativeSame =
      Functor.isoWhiskerLeft F nativeUnit ≪≫ Functor.rightUnitor F) :
    lift target (paste square unitSquare) direct nativeTower ≪≫ eqToIso rawSame =
      Functor.isoWhiskerLeft L (lift target unitSquare (unit E') nativeUnit) ≪≫
        Functor.rightUnitor L := by
  subst L'
  subst F'
  have h : direct = square := eq_of_heq evaluationSame
  subst direct
  simp only [eqToIso_refl, Iso.trans_refl] at coherence ⊢
  rw [lift_whiskerLeft target _ _ _ square, lift_rightUnitor target square, lift_trans]
  rw [coherence]

end Units
end SHIGURE.SemanticChanges.EvaluatedTransport
