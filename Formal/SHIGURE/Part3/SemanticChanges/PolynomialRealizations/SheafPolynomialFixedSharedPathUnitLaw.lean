import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeUnits

/-! # Reflecting the coefficient unit law through evaluation

The same ContextUnitLaw is used on the two sides. The evaluation
squares include the two coefficient actions and the supported restriction.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges.EvaluatedTransport

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E₀ : X ⥤ A} {E₁ : Y ⥤ B}
  {L : X ⥤ Y} {M : Y ⥤ Y} {N : X ⥤ X}
  {F : A ⥤ B} {G : B ⥤ B} {H : A ⥤ A}
  (source : E₀.FullyFaithful) (target : E₁.FullyFaithful)
  (route : L ⋙ E₁ ≅ E₀ ⋙ F) (lower : M ⋙ E₁ ≅ E₁ ⋙ G) (upper : N ⋙ E₀ ≅ E₀ ⋙ H)
  {unitLower : G ≅ 𝟭 B} {unitUpper : H ≅ 𝟭 A} {χ : F ⋙ G ≅ H ⋙ F}

/-- Theorem 7.7. Lifting all three comparisons through fully faithful
evaluation preserves the same coefficient unit law of Theorem 7.6. -/
theorem ContextUnitLaw.reflect (law : ContextUnitLaw F χ unitUpper unitLower) :
    ContextUnitLaw L (lift target (paste route lower) (paste upper route) χ)
      (lift source upper (unit E₀) unitUpper) (lift target lower (unit E₁) unitLower) := by
  have pasted := lift_interchange_right_unit source target route lower upper unitLower unitUpper χ
    (by
      apply Iso.ext
      apply NatTrans.ext
      funext x
      simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app,
        Functor.id_obj, Functor.comp_obj, Category.comp_id] using
          (law x).symm)
  intro x
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app,
        Functor.id_obj, Functor.comp_obj, Category.comp_id] using
      congrArg (fun e => e.hom.app x) pasted.symm

end SHIGURE.PolynomialRealizations.FixedShared
