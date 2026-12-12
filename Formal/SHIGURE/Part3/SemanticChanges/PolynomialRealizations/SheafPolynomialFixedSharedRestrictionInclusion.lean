import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContext

/-! # Original ambient inclusion after strict polynomial context restriction -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Forget the strict fiber condition after the original supported restriction. -/
theorem restrictTotal_forget_eq {U V : NamedContext D K} (inside : U ≤ V)
    (data : SharedModels X K) :
    type_of% (transport_forget (totalReduct D V X) (totalReduct D U X)
    (polynomialChosenModeContextChange D inside.choose X) (𝟭 _)
    (total_reduct_context D inside X) data) :=
  transport_forget (totalReduct D V X) (totalReduct D U X)
    (polynomialChosenModeContextChange D inside.choose X) (𝟭 _)
    (total_reduct_context D inside X) data

end SHIGURE.PolynomialRealizations.FixedShared
