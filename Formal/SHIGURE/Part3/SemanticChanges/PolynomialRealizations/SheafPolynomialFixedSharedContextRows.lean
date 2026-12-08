import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotal

/-! # Retained original polynomial shared names along a supported context row -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges DeclarationContext
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory NativeSetTotalConsumers

variable {K : Signature.{u}}

/-- Retaining names along a declaration inclusion gives its actual quotient triangle. -/
private theorem contextNamedTriangle {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
    (inside : U ≤ V) (names : Subsignature K (Selected.signature U)) :
    names.val.ambientHom ≫ Theory.ofInterpretation (SetTheory.contextInterpretation inside) =
      (retainedContextNames inside names).val.ambientHom := by
  have named := SignatureNames.ambientHom_comp (T := Selected.theory V)
    (Selected.namesOfLE inside) names.val
  have comparison := (Theory.ofInterpretation_eq_iff
    (((Selected.namesOfLE inside).comp names.val).toInterpretation (T := Selected.theory V))
    (((Selected.namesOfLE inside).toInterpretation (T := Selected.theory V)).comp
      (names.val.toInterpretation (T := (Selected.signature U).emptyTheory)))).1 named
  exact (Theory.ofInterpretation_comp _ _).trans
    ((Theory.ofInterpretation_eq_iff _ _).2 comparison.symm)

variable [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The actual supported row restriction keeps the entire fixed original named reduct. -/
theorem context_reduct_transformation {U V : NamedContext D K} (inside : U ≤ V) (X : Scheme.{u}) :
    chosenContextRestriction D inside.choose ≫ reductTransformation D U X =
      reductTransformation D V X := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  let f := SetTheory.contextInterpretation (inside.choose i.unop)
  have triangle :
      SignatureNames.ambientHom (T := Selected.theory (U.ctx.val i.unop)) (U.names i.unop).val ≫
        Theory.ofInterpretation f =
      SignatureNames.ambientHom (T := Selected.theory (V.ctx.val i.unop)) (V.names i.unop).val := by
    rw [← inside.choose_spec i.unop]
    exact contextNamedTriangle (inside.choose i.unop) (U.names i.unop)
  exact namedPullbackSquare (X := X)
    (S := (ContextFamilies.chosenTheory D U.ctx).obj i.unop)
    (T := (ContextFamilies.chosenTheory D V.ctx).obj i.unop)
    (ObjectProperty.homMk (Theory.ofInterpretation f))
    (U.names i.unop).val (V.names i.unop).val triangle

end SHIGURE.PolynomialRealizations.FixedShared
