import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # Independent fixed comparisons of primitive path edges -/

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
variable (U : NamedContext D K)

/-- Theorem 7.6. Identifying the independent comparisons with raw
morphisms only requires an object bijection to the fixed arrows. -/
private def comparisons {I : Type*} [Category* I] {F : TheorySemantics I}
    {C : Type*} [Category* C] (p : TotalCategory F ⥤ C) (d : C) {P : Type*}
    (e : P ≃ Arrow (p.Fiber d)) (A B : RawArrowPaths.Records e) :
    FixedTotalComparison p d (e A) (e B) ≃ (A ⟶ B) :=
  (fixedChangeHomEquiv p d (RawArrowPaths.coreObjects e A)
    (RawArrowPaths.coreObjects e B)).trans
    (InducedCategory.homEquiv (F := RawArrowPaths.coreObjects e) (X := A) (Y := B)).symm

/-- Theorem 7.6. Every primitive comparison and the two endpoint
identities are recovered from one morphism, in both directions. -/
def primitiveComparisonEquiv (A B : PrimitiveChanges D U data) :
    FixedTotalComparison (totalReduct D U X) data
      (primitiveArrowEquiv D U data A) (primitiveArrowEquiv D U data B) ≃ (A ⟶ B) :=
  comparisons (totalReduct D U X) data (primitiveArrowEquiv D U data) A B

/-- Theorem 7.6. Evaluation returns the actual comparison in the whole
fixed category, retaining both given theory and state isomorphisms. -/
theorem primitiveEquivalence_map (A B : PrimitiveChanges D U data)
    (c : FixedTotalComparison (totalReduct D U X) data
      (primitiveArrowEquiv D U data A) (primitiveArrowEquiv D U data B)) :
    (primitiveEquivalence D U data).functor.map (primitiveComparisonEquiv D U A B c) =
      fixedComparisonEquiv D U ((primitiveEquivalence D U data).functor.obj A)
        ((primitiveEquivalence D U data).functor.obj B) c := rfl

end SHIGURE.PolynomialRealizations.FixedShared
