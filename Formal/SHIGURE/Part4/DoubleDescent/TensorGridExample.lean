import Formal.SHIGURE.Part4.DoubleDescent.TensorGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample

/-! # A noninvertible map between two double families of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.TensorGrid.Example
open AlgebraicGeometry CategoryTheory SchemeDescent TensorBridge TensorBridge.Example
  Reconstruction
universe u v w t a b c d
attribute [local instance] restrict_equiv

/-- The identity remains invertible. The collapse remains noninvertible
after both restrictions, and the comparison is natural for that map. -/
theorem grid_contrast (C : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))
    (K : DeclarationCover context) :
    let R := (coeffStage C K).restrict
    let f := R.map collapse
    IsIso (R.map (𝟙 (model 0))) ∧ ¬ IsIso f ∧
      (functor (UC C K)).map f ≫ (xi C K).hom.app _ =
        (xi C K).hom.app _ ≫ (functor (CU C K)).map f := by
  intro R f
  exact ⟨inferInstance, fun _ => collapse_not_isIso (isIso_of_reflects_iso _ R),
    (xi C K).hom.naturality f⟩

end SHIGURE.TensorGrid.Example
