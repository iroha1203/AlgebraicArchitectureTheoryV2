import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedRecoverySquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignSolutionReduction

/-! # The conditional comparison at the nonflat test

## Implementation notes

Specialize the comparison on both complete fibers, retaining
the same allowed singleton as in the integral and reduced tests.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PrimitiveDiagramCoefficientContextExamples

/-- Use the translation group from the integral comparison in Corollary 8.9. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The same theory and names remain at the two ends of the loop. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the naturality test of Corollary 8.9. The same positive section underlies both
conditional fibers in the comparison at the characteristic-two point. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- The characteristic-two test of the integral record. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction
/-- Coefficient arrow for Corollary 8.9. The nonflat reduction over the integer spectrum tests the
recovery square with the same allowed singleton on both sides. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

local notation "G" => independentLawfulGroupoid index integral
local notation "H" => independentLawfulGroupoid index special
local notation "d" => (fun i => IndependentMarkedDiagram.OriginalExtraCoordinates.pullback modTwo (decl i))

variable (side : EndpointChoice)
local notation "F" => (gatedIndependentIndexedEdge index integral (markedAtlasLocus index decl)
  signEdge ⋙ EndpointChoice.functor side _)
local notation "F'" => (gatedIndependentIndexedEdge index special (markedAtlasLocus index d)
  signEdge ⋙ EndpointChoice.functor side _)
local notation "a" => Functor.obj F signAdmitted
local notation "B" => Functor.core (nativePolynomialPullback modTwo.left)
local notation "b" => Functor.obj B a
local notation "L" => coefficientLocus index modTwo decl
local notation "ep" => locusEndpointSquare index modTwo decl signEdge side
local notation "D" => endpointFiberMap L B ep a b (Iso.refl b)

local notation "K" => framedReindex index modTwo decl
local notation "e" => framedSyntaxEquivalence index decl
local notation "e'" => framedSyntaxEquivalence index d
local notation "cmp" => framedLocusSquare index modTwo decl

/-- Corollary 8.9. Reduction of the accepted, fixed record commutes
with recovery on all comparisons, including at the two ends of the loop. -/
def signRecoverySquare :
    letI := G
    letI := H
    let E : EndpointFiber F a ⥤ Discrete Bool := (Functor.const _).obj (Discrete.mk true)
    let E' : EndpointFiber F' b ⥤ Discrete Bool := (Functor.const _).obj (Discrete.mk true)
    let V : Set Bool := {true}
    let h : ∀ z ∈ V, id z ∈ V := fun _ hz => hz
    let n : D ⋙ E' ≅ E ⋙ Discrete.functor (fun z : Bool => Discrete.mk (id z)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
    let c := candidateEndpointTransportCell e e' K L B F F' cmp ep
    let w := candidateTransportEvaluation e e' K L B F F' cmp ep a b (Iso.refl b) E E' id n
    conditionalFiberMap K B c a b (Iso.refl b) id V V h (candidateEndpointComparison e F a ⋙ E)
        (candidateEndpointComparison e' F' b ⋙ E') w ⋙
      (framedEndpointRecovery index special d signEdge side b E' V).functor ≅
      (framedEndpointRecovery index integral decl signEdge side a E V).functor ⋙
        conditionalFiberMap L B ep a b (Iso.refl b) id V V h E E' n := by
  letI := G
  letI := H
  intro E E' V h n
  exact framedRecoverySquare index modTwo decl signEdge side a b (Iso.refl b) id V V h E E' n

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
