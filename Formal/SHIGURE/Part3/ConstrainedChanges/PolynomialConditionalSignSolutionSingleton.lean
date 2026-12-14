import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignSolutionLoop

/-! # The one-point test at the integral endpoints

## Implementation notes

Check both outcomes of (8.1) on the same record. Keep the
nonidentity translation in the accepted fiber. The other
allowed subset is nonempty but misses the actual value.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the singleton test of Construction 8.8. Holding the theory constant preserves the same
translation loop as the allowed Boolean value changes. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Retain the positive prescription of Definition 8.5. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral
local notation "gate" => markedAtlasLocus index decl

variable (side : EndpointChoice)
local notation "F" => (gatedIndependentIndexedEdge index integral gate signEdge ⋙
    EndpointChoice.functor side _)
local notation "a" => Functor.obj F signAdmitted

/-- Construction 8.8 and Corollary 8.9. For either endpoint
the one-point evaluation admits the comparison exactly when
its actual value is allowed. -/
theorem signSolution_singleton :
    letI := G
    let E : EndpointFiber F a ⥤ Discrete Bool := (Functor.const _).obj (Discrete.mk true)
    let V : Set Bool := {true}
    let W : Set Bool := {false}
    (∃ (y : EvaluatedFiber E V) (f : y ⟶ y),
      (framedEndpointRecovery index integral decl signEdge side a E V).inverse.map f ≠ 𝟙 _) ∧
      ¬ Nonempty (EvaluatedFiber E W) := by
  letI := G
  intro E V W
  constructor
  · obtain ⟨y, f, _, _, ne⟩ := signSolutionLoop side E V (Set.mem_singleton true)
    exact ⟨y, f, ne⟩
  · rintro ⟨y⟩
    have hv : true = y.snd.as.val := Discrete.eq_of_hom y.iso.hom
    have hw : y.snd.as.val = false := Set.mem_singleton_iff.mp y.snd.as.property
    cases hv.trans hw

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
