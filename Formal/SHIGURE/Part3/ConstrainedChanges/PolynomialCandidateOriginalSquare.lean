import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChangeWhole

/-! # Detecting commuting squares on original marked diagrams

## Implementation notes

Keep both the translation and the whole comparison. The named
equations are properties of the same two data.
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

/-- Naturality in the full marked groupoid of Definition 8.5
follows from the two actual projections of its comparisons. -/
theorem originalSquare {A B C D : Σ i, IndependentLawfulObjects (P := P) T i} :
    letI := GT
    ∀ (p : A ⟶ B) (q : B ⟶ D) (r : A ⟶ C) (s : C ⟶ D),
      p.val.index ≫ q.val.index = r.val.index ≫ s.val.index →
      p.val.whole ≪≫ q.val.whole = r.val.whole ≪≫ s.val.whole →
      p ≫ q = r ≫ s := by
  letI := GT
  intro p q r s hi hw
  exact Subtype.ext (Comparison.ext
    (a := p.val.trans q.val) (b := r.val.trans s.val) hi hw)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
