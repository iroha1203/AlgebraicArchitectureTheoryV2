import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChangeWhole

/-! # Reading the index and whole execution faithfully

## Implementation notes

Keep the translation even when all its actions on names and on
individual theories are identities. The pin equations are properties.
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

/-- Retain the actual translation of Definition 8.5 and the
entire original execution in the comparison test of Theorem 8.6. -/
def originalRead :
    letI := GT
    (Σ i, IndependentLawfulObjects (P := P) T i) ⥤
      I × Core (S.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left)) := by
  letI := GT
  exact {
    obj := fun D => (D.1, .mk (originalExecution (same := same) D))
    map := fun m => (m.val.index, ⟨m.val.whole⟩)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- In Theorem 8.6 the two projections jointly detect equality
of marked arrows without assuming a faithful translation action. -/
theorem originalRead_faithful :
    letI := GT
    (originalRead (T := T) J).Faithful := by
  letI := GT
  constructor
  intro D E m n h
  exact Subtype.ext (Comparison.ext (a := m.val) (b := n.val)
    (congrArg Prod.fst h) (congrArg (fun a => a.2.iso) h))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
