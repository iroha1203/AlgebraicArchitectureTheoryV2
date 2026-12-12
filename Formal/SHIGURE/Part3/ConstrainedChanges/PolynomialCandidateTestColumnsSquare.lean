import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsMap

/-! # Transport of retained column squares to a test scheme

## Implementation notes

The selected column maps need only be natural in the source
module. The square is proved for arbitrary columns over the test,
without extending them to global sections.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram PolynomialCandidateNativePins

variable {X Y : Scheme.{u}} {A B C D : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (q : Y ⟶ X)

local notation "pull" => nativePolynomialPullback q

/-- Theorem 8.6. The comparison square on actual sheaf columns
survives passage to a chart with its own arbitrary local basis. -/
theorem testColumns_square (f : A ⟶ B) (g : C ⟶ D)
    (ι : ∀ M : X.Modules, Points M A → Points M C)
    (κ : ∀ M : X.Modules, Points M B → Points M D)
    (hκ : ∀ {L M : X.Modules} (a : L ⟶ M) (p : Points M B),
      κ L (preColumn a p) = preColumn a (κ M p))
    (comm : ∀ (M : X.Modules) p, κ M (PolynomialCandidateNativePins.map M f p) =
      PolynomialCandidateNativePins.map M g (ι M p))
    (N : Y.Modules) (p : Points N ((pull).obj A)) :
    testColumns q κ N (PolynomialCandidateNativePins.map N ((pull).map f) p) =
      PolynomialCandidateNativePins.map N ((pull).map g) (testColumns q ι N p) := by
  have act : (fun M => κ M ∘ PolynomialCandidateNativePins.map M f) =
      (fun M => PolynomialCandidateNativePins.map M g ∘ ι M) := by
    funext M x
    exact comm M x
  rw [← testColumns_map q f, ← testColumns_map q g, ← testColumns_comp q _ _ hκ,
    act, testColumns_comp q _ _ (fun a x => map_preColumn g a x)]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
