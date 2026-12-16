import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveComparison

/-! # Restriction of a noninvertible arrow in the polynomial coefficient diagram of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolyBridge.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example
  SheafPolynomialBasicExamples CoeffPairs.Nerve
universe t u v a b w

/-- For the identity chart and the full declaration piece, the comparison to the fields
is an equivalence, restriction fixes the fields and the pullback has its unit isomorphism. -/
private theorem reflect {C D : Type u} [Category.{v} C] [Category.{v} D]
    (H R : C ⥤ C) (B : C ⥤ D) [B.IsEquivalence]
    (e : R ⋙ B = B) (η : H ≅ 𝟭 _) {X : C} (m : X ⟶ X) (h : IsIso ((H ⋙ R).map m)) :
    IsIso m := by
  have t : IsIso ((R ⋙ B).map (H.map m)) := B.map_isIso ((H ⋙ R).map m)
  rw [e] at t
  haveI : IsIso (H.map m) := isIso_of_reflects_iso (H.map m) B
  have eq : m = η.inv.app X ≫ H.map m ≫ η.hom.app X := by
    rw [η.hom.naturality, Iso.inv_hom_id_app_assoc]
    rfl
  rw [eq]
  infer_instance

/-- In the polynomial case of Theorem 10.6 the mixed square keeps the given map.
All three sorts and their symbols are retained. On the single identity chart
pullback preserves the identity and cannot make the collapse invertible. -/
theorem diagram_contrast :
    let D := diagram (P := presentation) (fun _ => 1) zeroBounds
      (DeclarationContext.full presentation)
    let f := fun _ : Unit => 𝟙 base
    let E := CoeffPairs.Nerve.compare D f ⋙ (valid D f).ι ⋙
      ((diagramCut (P := presentation) (U := DeclarationContext.full presentation)
        (fun _ => 1) zeroBounds le_rfl).reduct f).apply
    IsIso (E.map (𝟙 model)) ∧ ¬ IsIso (E.map lifted) := by
  intro D f E
  refine ⟨inferInstance, fun h => ?_⟩
  let L := E ⋙ Transition.forget _ _ ⋙ Pi.eval (fun _ : Unit => Whole (P := presentation)
    (fun _ => 1) zeroBounds base (DeclarationContext.full presentation)) ()
  haveI : IsIso (L.map lifted) := by
    change IsIso ((Transition.forget _ _ ⋙ Pi.eval _ ()).map (E.map lifted))
    infer_instance
  apply recovered_collapse.2
  let U := DeclarationContext.full presentation
  let R := PolySupport.restriction (P := presentation) (fun _ => 1) zeroBounds base (le_refl U)
  let B := fields (P := presentation) (fun _ => 1) zeroBounds base U
  let H := sheafPolynomialModelPullback (T := theory U) (n := fun _ => 1)
    (d := bounds zeroBounds U) (𝟙 base)
  letI : B.IsEquivalence := fields_isEquivalence _ _ _ _
  exact reflect H R B (PolySupport.restriction_fields _ _ _ _)
    (sheafPolynomialModelPullbackId base) lifted (inferInstanceAs (IsIso (L.map lifted)))

end SHIGURE.PolyBridge.Example
