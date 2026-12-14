import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignEndpointReduction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRecoverEvaluatedLoop

/-! # Conditional solutions of the reduced signed example

## Implementation notes

Use the actual transported endpoint record in characteristic two.
The singleton tests differ only in which value is accepted.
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
/-- Declaration for the reduced solutions of Corollary 8.9. The positive section fixes the
transported record while the accepted singleton varies. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- The characteristic-two test of the integral record. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction
/-- Map of tests for Construction 8.8. Reduction modulo two pulls the integral endpoint data to the
characteristic-two fiber where the two singleton conditions are compared. -/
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
local notation "x" => endpointFiberObj F a signAdmitted (Iso.refl _)

/-- Corollary 8.9. In characteristic two the accepted endpoint
still has a nonidentity syntax loop over the transported record.
The opposite singleton excludes even the underlying solution. -/
theorem signSolution_reduction :
    letI := G
    letI := H
    let E : EndpointFiber F' b ⥤ Discrete Bool := (Functor.const _).obj (Discrete.mk true)
    let V : Set Bool := {true}
    let W : Set Bool := {false}
    (∃ (y : EvaluatedFiber E V) (m : y ⟶ y), y.fst = (D).obj x ∧
      (framedEndpointRecovery index special d signEdge side b E V).inverse.map m ≠ 𝟙 _) ∧
      ¬ Nonempty (EvaluatedFiber E W) := by
  letI := G
  letI := H
  intro E V W
  constructor
  · obtain ⟨m, _, ne⟩ := (signEndpoint_reduction side).2
    let e := framedEndpointRecovery index special d signEdge side b E V
    obtain ⟨y, n, h, _, hn⟩ := recoverEvaluatedLoop E V e ((D).obj x) ((D).map m)
      ne (Set.mem_singleton true)
    exact ⟨y, n, h, hn⟩
  · rintro ⟨y⟩
    have hv : true = y.snd.as.val := Discrete.eq_of_hom y.iso.hom
    have hw : y.snd.as.val = false := Set.mem_singleton_iff.mp y.snd.as.property
    cases hv.trans hw

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
