import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverStructureMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadSquare

/-! # The coefficient family seen by the faithful reading

## Implementation notes

Keep both the translation and the entire diagram core. Restrict
the original scheme family along the forgetful functor.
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
    (f : U ⟶ T) (g : V ⟶ U)

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J

/-- The comparison family of Theorem 8.6 remembers translations
even when they all act trivially on the chosen theory. -/
def comparisonFamily (I : Type u) [Groupoid.{u} I] (S : FiniteDiagramPresentation.{u}) :=
  withConstantIndex I (diagramGroupoidFamily
    (totalCoefficientFamily LocallyFreePolynomialModels.schemeCoefficientFamily) S.Execution)

/-- The actual objects of Definition 8.5 with their original
groupoid, at each base of Theorem 8.6. -/
def originalFiber (a : (Over (Spec (.of k)))ᵒᵖ) : Cat.{u,u+1} :=
  letI := independentLawfulGroupoid J a.unop
  Cat.of (Σ i, IndependentLawfulObjects (P := P) a.unop i)

/-- The target of evaluation in Theorem 8.6 restricted to schemes
over the original ground ring, retaining the structure map. -/
def restrictedComparisonFamily (k : Type u) [CommRing k]
    (I : Type u) [Groupoid.{u} I] (S : FiniteDiagramPresentation.{u}) :=
  (Over.forget (Spec (.of k))).op.toPseudoFunctor.comp (comparisonFamily I S)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
