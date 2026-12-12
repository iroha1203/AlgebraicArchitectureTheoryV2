import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionCompRoutes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionTyped

/-! # Composition of supported restrictions on the rooted mixed comparison

## Implementation notes

The statement uses type_of% to specialize the generic comparison before
unfolding the total categories. Its ingredients are the actual coefficient
functors, rebaseTotalPoint and the context square defining rootedCoefficientContextIso.
This keeps the transport equalities in the formula from Theorem 7.7.
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {S T : Over X} (f : T ⟶ S)
variable {U V W : NamedContext D K} (i : U ≤ V) (j : V ≤ W)

/-- Composition law in Theorems 7.6 and 7.7. The two supported inclusions
in the polynomial mode of Setting 7.1 give the three actual context squares
and the source and target comparisons on the original shared data. -/
theorem rootedCoefficientContext_restrictComp (A : FixedTotal D W (rootedData data S)) :
    type_of% (restrictionCompRoutes
    (totalReduct D U T.left) (totalReduct D V T.left) (totalReduct D W T.left)
    (namedTotalRestriction D i T.left)
    (namedTotalRestriction D j T.left)
    (namedTotalRestriction D (i.trans j) T.left)
    (namedRestrictionReduct D i T.left) (namedRestrictionReduct D j T.left)
    (namedRestrictionReduct D (i.trans j) T.left) (rootedDataMap data f)
    (rebaseTotalPoint D U (rootedDataMap data f)) (rebaseTotalPoint D V (rootedDataMap data f))
    (rebaseTotalPoint D W (rootedDataMap data f))
    (restrictTotal D (data := rootedData data S) i) (restrictTotal D (data := rootedData data S) j)
    (restrictTotal D (data := rootedData data S) (i.trans j))
    (coefficientTotal D U f.left (rootedData data S))
    (coefficientTotal D V f.left (rootedData data S))
    (coefficientTotal D W f.left (rootedData data S))
    (coefficientTotal_context D i f.left (rootedData data S))
    (coefficientTotal_context D j f.left (rootedData data S))
    (coefficientTotal_context D (i.trans j) f.left (rootedData data S))
    (restrictTotal_comp D i j (rootedData data S)) (restrictTotal_comp D i j (rootedData data T))
    (namedRestrictionComp D i j T.left) A) :=
  restrictionCompRoutes
    (totalReduct D U T.left) (totalReduct D V T.left) (totalReduct D W T.left)
    (namedTotalRestriction D i T.left)
    (namedTotalRestriction D j T.left)
    (namedTotalRestriction D (i.trans j) T.left)
    (namedRestrictionReduct D i T.left) (namedRestrictionReduct D j T.left)
    (namedRestrictionReduct D (i.trans j) T.left) (rootedDataMap data f)
    (rebaseTotalPoint D U (rootedDataMap data f)) (rebaseTotalPoint D V (rootedDataMap data f))
    (rebaseTotalPoint D W (rootedDataMap data f))
    (restrictTotal D (data := rootedData data S) i) (restrictTotal D (data := rootedData data S) j)
    (restrictTotal D (data := rootedData data S) (i.trans j))
    (coefficientTotal D U f.left (rootedData data S))
    (coefficientTotal D V f.left (rootedData data S))
    (coefficientTotal D W f.left (rootedData data S))
    (coefficientTotal_context D i f.left (rootedData data S))
    (coefficientTotal_context D j f.left (rootedData data S))
    (coefficientTotal_context D (i.trans j) f.left (rootedData data S))
    (restrictTotal_comp D i j (rootedData data S)) (restrictTotal_comp D i j (rootedData data T))
    (namedRestrictionComp D i j T.left) A

end SHIGURE.PolynomialRealizations.FixedShared
