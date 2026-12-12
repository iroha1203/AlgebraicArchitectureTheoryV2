import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaPasting
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Interchange for two fixed-interpretation transports of Theorem 7.6

## Implementation notes

The strict squares at the endpoints give equality transports, even
when the intermediate categories of the two routes differ. The source
presentations can vary, so their evaluations enter both pastes.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.FixedPrimitiveChange
open CategoryTheory EvaluatedTransport

variable {C D C' D' C'' D'' C₁ D₁ : Type*}
  [Category C] [Category D] [Category C'] [Category D'] [Category C''] [Category D'']
  [Category C₁] [Category D₁]
  {F : D ⥤ C} {G : D' ⥤ C'} {H : D'' ⥤ C''} {G₁ : D₁ ⥤ C₁}
  {L : C ⥤ C'} {R : D ⥤ D'} {M : C' ⥤ C''} {S : D' ⥤ D''}
  {L₁ : C ⥤ C₁} {R₁ : D ⥤ D₁} {M₁ : C₁ ⥤ C''} {S₁ : D₁ ⥤ D''}

/-- Theorem 7.6. For strictly commuting model squares the two pastes
agree on every target model by transitivity of equality transport. -/
def nativeTransportMixedOfEq
    (χ : F ⋙ L = R ⋙ G) (ψ : G ⋙ M = S ⋙ H)
    (χ₁ : F ⋙ L₁ = R₁ ⋙ G₁) (ψ₁ : G₁ ⋙ M₁ = S₁ ⋙ H)
    (a : L ⋙ M = L₁ ⋙ M₁) (b : R ⋙ S = R₁ ⋙ S₁) :
    nativeTransport L R (eqToIso χ) ⋙ nativeTransport M S (eqToIso ψ) ≅
      nativeTransport L₁ R₁ (eqToIso χ₁) ⋙ nativeTransport M₁ S₁ (eqToIso ψ₁) :=
  nativeTransportMixed (eqToIso χ) (eqToIso ψ) (eqToIso χ₁) (eqToIso ψ₁)
    (eqToIso a) (eqToIso b) (by
      intro Y
      simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans])

variable {A A' A₁ A'' B B' B₁ B'' : Type*}
  [Category* A] [Category* A'] [Category* A₁] [Category* A'']
  [Category* B] [Category* B'] [Category* B₁] [Category* B'']
  (E : A ≌ B) (E' : A' ≌ B') (E₁ : A₁ ≌ B₁) (E'' : A'' ≌ B'')
  {U : B ⥤ B'} {V : B' ⥤ B''} {U₁ : B ⥤ B₁} {V₁ : B₁ ⥤ B''}

/-- Theorem 7.6. The actual comparison of the two native routes lifts
through the primitive equivalence at the common target. -/
def presentMixed (square : U ⋙ V ≅ U₁ ⋙ V₁) :
    presentTransport E E' U ⋙ presentTransport E' E'' V ≅
      presentTransport E E₁ U₁ ⋙ presentTransport E₁ E'' V₁ :=
  lift (Functor.FullyFaithful.ofFullyFaithful E''.functor)
    (paste (presentTransportEvaluation E E' U) (presentTransportEvaluation E' E'' V))
    (paste (presentTransportEvaluation E E₁ U₁) (presentTransportEvaluation E₁ E'' V₁)) square

/-- Theorem 7.6. Both pastes give the same natural isomorphism on the
original models and on every comparison between them. -/
theorem presentMixed_paste (square : U ⋙ V ≅ U₁ ⋙ V₁) :
    Functor.isoWhiskerRight (presentMixed E E' E₁ E'' square) E''.functor ≪≫
        paste (presentTransportEvaluation E E₁ U₁) (presentTransportEvaluation E₁ E'' V₁) =
      paste (presentTransportEvaluation E E' U) (presentTransportEvaluation E' E'' V) ≪≫
        Functor.isoWhiskerLeft E.functor square :=
  lift_paste (Functor.FullyFaithful.ofFullyFaithful E''.functor) _ _ _

end SHIGURE.SemanticChanges.FixedPrimitiveChange
