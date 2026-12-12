import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextDiagram

/-! # Ambient readings of the strict context equalities and mixed comparison -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges SheafContextFamilies NativeSetFixedTheory

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Identity of the actual row restriction before passing to a fiber.
Input for Theorem 7.6 from the diagram of chosen interpretations
and supported inclusions in Construction 7.5. -/
theorem totalContext_id (U : D.ClosedContextFamily) (T : Scheme.{u}) :
    polynomialChosenModeContextChange D (le_refl U) T =
      𝟭 (TotalCategory (chosenModels D U T).toPseudoFunctor') :=
  (congrArg StrictSetRowTransport.total (chosenContextRestriction_id (X := T) D U)).trans
    (StrictSetRowTransport.total_id _)

/-- Composition of the actual row restrictions before passing to a fiber.
Input for Theorem 7.6 from the diagram of chosen interpretations
and supported inclusions in Construction 7.5. -/
theorem totalContext_comp {U V W : D.ClosedContextFamily} (i : U ≤ V) (j : V ≤ W)
    (T : Scheme.{u}) :
    polynomialChosenModeContextChange D j T ⋙ polynomialChosenModeContextChange D i T =
      polynomialChosenModeContextChange D (i.trans j) T :=
  (StrictSetRowTransport.total_comp (chosenContextRestriction (X := T) D j)
    (chosenContextRestriction D i)).symm.trans
      (congrArg StrictSetRowTransport.total (chosenContextRestriction_comp D j i))

end SHIGURE.PolynomialRealizations.FixedShared
