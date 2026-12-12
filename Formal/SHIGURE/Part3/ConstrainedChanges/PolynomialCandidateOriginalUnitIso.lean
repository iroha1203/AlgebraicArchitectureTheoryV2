import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComponentWhole

/-! # Naturality of the original marked unit

## Implementation notes

Compare translations and whole execution isomorphisms separately.
In particular no faithfulness of the action on names is needed.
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

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J

/-- The pullback by the identity is naturally isomorphic to the
identity on all independent marked diagrams of Definition 8.5. -/
def originalUnitIso :
    letI := GT
    pull (𝟙 T) ≅ 𝟭 (Σ i, IndependentLawfulObjects (P := P) T i) := by
  letI := GT
  refine NatIso.ofComponents (fun D => originalUnitComponent J D) ?_
  intro D E m
  apply originalSquare J
  · rw [originalChange_index, originalUnitComponent_index, originalUnitComponent_index]
    exact (Category.comp_id m.val.index).trans (Category.id_comp m.val.index).symm
  · rw [originalChange_whole, originalUnitComponent_whole, originalUnitComponent_whole]
    exact unitRoute_natural (nativePolynomialPullback (𝟙 T.left)) (nativePolynomialPullbackUnit T.left)
      (originalExecutionChange J (𝟙 T) D) (originalExecutionChange J (𝟙 T) E) m.val.whole

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
