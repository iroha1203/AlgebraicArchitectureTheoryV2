import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Reading a presentation over its fixed records

## Implementation notes

The comparison functor of Corollary 8.9 is fully faithful.
Forgetting the witness of membership in a subset is also fully
faithful, even when its image omits some endpoint records.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory

/-- Read the record of an arbitrary presentation of (8.1),
with its complete fixed identification. -/
def solutionRecords {A C Z : Type*} [Category* A] [Groupoid C]
    {ev : C ⥤ Discrete Z} {V : Set Z} (e : A ≌ EvaluatedFiber ev V) : A ⥤ C :=
  e.functor ⋙ forgetEvaluationWitness ev V ⋙ (Good ev V).ι

/-- All comparisons between the selected endpoint records remain
available for transport, since membership is a mere property. -/
def solutionRecordsFullyFaithful {A C Z : Type*} [Category* A] [Groupoid C]
    {ev : C ⥤ Discrete Z} {V : Set Z} (e : A ≌ EvaluatedFiber ev V) :
    (solutionRecords e).FullyFaithful :=
  e.fullyFaithfulFunctor.comp
    ((evaluatedFullSubcategoryEquivalence ev V).symm.fullyFaithfulFunctor.comp
      (Good ev V).fullyFaithfulι)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
