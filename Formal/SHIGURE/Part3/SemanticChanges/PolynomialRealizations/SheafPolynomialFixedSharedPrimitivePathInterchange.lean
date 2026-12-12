import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePathTransport

/-! # Supported coefficient and context interchange at each primitive edge

The actual context square identifies the two routes. Its components act
on each endpoint of an assembled edge, including the two path gluing maps.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {Y : Scheme.{u}} {U V : NamedContext D K}

/-- Theorem 7.7. Compare the two iterated primitive transports by the same
square as the original fixed polynomial categories, at any adjacent pair
of vertices. The two adjacent maps include the chosen endpoint gluing. -/
theorem primitivePathInterchange (inside : U ≤ V) (f : Y ⟶ X) (data : SharedModels X K)
    {n : ℕ} (P : RawArrowPaths.Paths (primitiveArrowEquiv D V data) n) (i : Fin n) :
    type_of% (RawArrowPaths.mixed_adjacent
      (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
      (primitiveArrowEquiv D V ((SharedModels.pullback f).obj data))
      (primitiveArrowEquiv D U ((SharedModels.pullback f).obj data))
      (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
      (coefficientTotal D V f data)
      (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
      (eqToIso (coefficientTotal_context D inside f data)) P i) :=
  RawArrowPaths.mixed_adjacent
    (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
    (primitiveArrowEquiv D V ((SharedModels.pullback f).obj data))
    (primitiveArrowEquiv D U ((SharedModels.pullback f).obj data))
    (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
    (coefficientTotal D V f data)
    (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
    (eqToIso (coefficientTotal_context D inside f data)) P i

end SHIGURE.PolynomialRealizations.FixedShared
