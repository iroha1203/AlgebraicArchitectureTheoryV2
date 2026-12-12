import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMarkedFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBaseLocus

/-! # Restricting original diagrams to the admitted coefficient locus

## Implementation notes

Pull back the original family along the forgetful functor on
prescribed sections. Apply the original atlas predicate as a full
subcategory. Closure uses the supplied map on the prescribed values.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

/-- Theorem 8.6 allows arbitrary changes of coefficients. Forget
the prescribed sections of Definition 8.5 to use the original action. -/
def coefficientOriginalFamily :=
  (CategoryOfElements.π (coefficientDeclarations P)).toPseudoFunctor.comp (originalMarkedFamily J)

/-- The independently defined atlas condition of Definition 8.5
on every fiber of the original coefficient family. -/
def coefficientAdmission : (coefficientOriginalFamily J).ObjectProperty where
  prop X := by
    letI := independentLawfulGroupoid J X.as.1.unop
    exact markedAtlasLocus J X.as.2

/-- The original chart restrictions of Theorem 8.6 preserve
admission for the prescribed values on any target. -/
theorem coefficientAdmission_closed : (coefficientAdmission J).IsClosedUnderMapObj := by
  constructor
  intro X Y A h f
  exact coefficientBaseAdmits J f.as A h

/-- The full admitted comparison family of Theorem 8.6 over
the category of prescribed sections of Definition 8.5. -/
def coefficientLocusFamily :=
  letI := coefficientAdmission_closed J
  (coefficientAdmission J).fullsubcategory

/-- The action on each admitted fiber of Theorem 8.6 is the
restriction of the given original coefficient functor. -/
theorem coefficientLocusFamily_map {X Y : CoefficientBase P} (f : X ⟶ Y) :
    ((coefficientLocusFamily J).map f.toLoc).toFunctor = coefficientBaseLocus J f := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
