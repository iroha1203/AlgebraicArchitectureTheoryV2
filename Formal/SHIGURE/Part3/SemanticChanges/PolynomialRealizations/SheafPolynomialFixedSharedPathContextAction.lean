import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedStrictPathAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextDiagram

/-! # Supported context restriction on primitive polynomial paths

## Implementation notes

Use the original primitive arrow bijection at each base object.
This gives the same path category and the same action on every
gluing isomorphism as in the coefficient and context comparison.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Theorem 7.7. The actual supported restrictions of Construction 7.5
give the context action using the same path units and compositors as
the mixed comparison with coefficient change. -/
def primitiveContextAction (data : SharedModels X K) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete (NamedContext D K)ᵒᵖ) Cat :=
  strictPathAction (fun U : (NamedContext D K)ᵒᵖ => FixedTotal D U.unop data)
    (P := fun U => Σ A B : FixedTotal D U.unop data, PrimitiveFixedChange D U.unop A B)
    (fun U => primitiveArrowEquiv D U.unop data)
    (fun f => restrictTotal D (data := data) (leOfHom f.unop))
    (fun U => restrictTotal_id D U.unop data)
    (fun f g => restrictTotal_comp D (leOfHom g.unop) (leOfHom f.unop) data) n

end SHIGURE.PolynomialRealizations.FixedShared
