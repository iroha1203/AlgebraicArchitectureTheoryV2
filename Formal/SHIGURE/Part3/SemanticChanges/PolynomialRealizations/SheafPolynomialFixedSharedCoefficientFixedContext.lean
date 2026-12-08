import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientContext

/-! # Interchange in the original fixed polynomial fibers -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open NativeSetFixedTheory

section

variable {A B C E A' B' C' E' D' : Type*}
  [Category* A] [Category* B] [Category* C] [Category* E]
  [Category* A'] [Category* B'] [Category* C'] [Category* E'] [Category* D']

/-- Strict interchange of two complete routes on their original models and maps. -/
def completeRouteSquare (f : A ⥤ B) (g : B ⥤ E) (h : A ⥤ C) (k : C ⥤ E) : Prop :=
  f ⋙ g = h ⋙ k

/-- Interchange lifts from the exact ambient square into the same strict fiber. -/
private theorem completeRouteSquare_of_lift (p : E' ⥤ D') (data : D')
    (iA : A ⥤ A') (iB : B ⥤ B') (iC : C ⥤ C') (f : A ⥤ B) (g : B ⥤ p.Fiber data)
    (h : A ⥤ C) (k : C ⥤ p.Fiber data)
    (f' : A' ⥤ B') (g' : B' ⥤ E') (h' : A' ⥤ C') (k' : C' ⥤ E')
    (sf : f ⋙ iB = iA ⋙ f') (sg : g ⋙ Functor.Fiber.fiberInclusion = iB ⋙ g')
    (sh : h ⋙ iC = iA ⋙ h') (sk : k ⋙ Functor.Fiber.fiberInclusion = iC ⋙ k')
    (square : f' ⋙ g' = h' ⋙ k') : completeRouteSquare f g h k :=
  fiberFunctor_ext (liftCompositeSquare iA iB iC Functor.Fiber.fiberInclusion f g h k sf sg sh sk square)

end

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Original supported restriction commutes with coefficient change in the
same strict fiber of the same pulled shared datum. -/
theorem coefficientTotal_context {U V : NamedContext D K} (inside : U ≤ V)
    (f : Y ⟶ X) (data : SharedModels X K) :
    completeRouteSquare (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
      (coefficientTotal D V f data)
      (restrictTotal D (data := (SharedModels.pullback f).obj data) inside) :=
  completeRouteSquare_of_lift (totalReduct D U Y) ((SharedModels.pullback f).obj data)
    (Functor.Fiber.fiberInclusion (p := totalReduct D V X) (S := data))
    (Functor.Fiber.fiberInclusion (p := totalReduct D U X) (S := data))
    (Functor.Fiber.fiberInclusion (p := totalReduct D V Y) (S := (SharedModels.pullback f).obj data))
    (restrictTotal D (data := data) inside)
    (coefficientTotal D U f data)
    (coefficientTotal D V f data)
    (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
    (polynomialChosenModeContextChange D inside.choose X)
    (totalCoefficientChange D U.ctx f)
    (totalCoefficientChange D V.ctx f)
    (polynomialChosenModeContextChange D inside.choose Y)
    (restrictTotal_forget_eq D inside data) (coefficientTotal_forget_eq D U f data)
    (coefficientTotal_forget_eq D V f data)
    (restrictTotal_forget_eq D inside ((SharedModels.pullback f).obj data))
    (totalCoefficient_context D inside f)

end SHIGURE.PolynomialRealizations.FixedShared
