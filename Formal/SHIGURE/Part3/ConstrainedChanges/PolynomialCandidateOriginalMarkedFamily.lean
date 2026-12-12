import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadUnit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadComposition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFaithfulTransport

/-! # Coherent pullbacks on original independent marked diagrams

## Implementation notes

Use the given unit and compositor, without replacing coefficient
change by arbitrary choices of equivalent representatives. The
translation and whole execution jointly reflect the coherence laws.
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

/-- The naturality and coherence equations of Theorem 8.6 are
tested using both projections of the comparisons in Definition 8.5.
The underlying scheme coefficient family supplies coherence. -/
def originalTransport : FaithfulTransport (restrictedComparisonFamily k I S) (originalFiber J) where
  map f := originalIndependentPullback J f.unop
  mapId a := originalUnitIso (T := a.unop) J
  mapComp f g := (originalPairIso J f.unop g.unop).symm
  app a := originalRead (T := a.unop) J
  faithful a := originalRead_faithful (T := a.unop) J
  naturality f := originalReadSquare J f.unop
  unit a D := originalRead_unit (T := a.unop) J D
  composition f g D := originalRead_pair J f.unop g.unop D

/-- For Theorem 8.6 all original marked diagrams of Definition
8.5 form a coefficient pseudofunctor, with the given actions. -/
def originalMarkedFamily := (originalTransport J).family

/-- Theorem 8.6 keeps the translation and whole execution
pseudonaturally for every change over the fixed base. -/
def originalReadingComparison :
    FamilyComparison (originalMarkedFamily J) (restrictedComparisonFamily k I S) :=
  (originalTransport J).comparison

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
