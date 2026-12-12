import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadingPair

/-! # The coefficient compositor on the original marked diagrams

## Implementation notes

Take the specified identification on each bounded pullback.
All three named actions come from the original coefficient map.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (g : V ⟶ U)
    (D : Σ i, IndependentLawfulObjects (P := P) T i)
local notation "read" => readIndependentLawfulObjects (P := P) T
local notation "first" => pullbackIndependentData f read
local notation "twice" => pullbackIndependentData g first
local notation "direct" => pullbackIndependentData (CategoryStruct.comp g f) read
local notation "A" => Subtype.val (Sigma.snd D)
local notation "law" => Subtype.property (Sigma.snd D)
local notation "align" => same (Sigma.fst D)

local notation "afterF" => IndependentMarkedDiagram.pullback A f
local notation "lawF" => IndependentMarkedDiagram.pullbackOriginalRelations A f law

/-- Theorem 8.6 compares two successive original pullbacks with
the direct one over the identity translation of Definition 8.5,
retaining the transported whole comparison on every path. -/
def originalPairArrow :=
  readingPair J f g read first twice direct D
    (independentPulledExecutionIso align f A law)
    (independentPulledExecutionIso align g afterF lawF)
    (independentPulledExecutionIso align (g ≫ f) A law)
    (independentPulledExecutionIso_component_eqToIso align f A law)
    (independentPulledExecutionIso_component_eqToIso align g afterF lawF)
    (independentPulledExecutionIso_component_eqToIso align (g ≫ f) A law)
    (independentNamedPins_pullback J f read D)
    (independentNamedPins_pullback J g first D)
    (independentNamedPins_pullback J (g ≫ f) read D)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
