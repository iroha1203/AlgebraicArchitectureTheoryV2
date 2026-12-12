import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Observing recorded matrices at a vertex over an arbitrary scheme

## Implementation notes

All objects use the same vertex on the common shape. This lets us
compose on any common test scheme without choosing global bases.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

open PolynomialCandidateNativePins

local notation "H" => independentMarkedGroupoid J (readRecordedCandidate decl)
local notation "M" => recordedMatrixGroupoid J decl
local notation "rows" => ofIndependentDiagrams (alignment := same) (readRecordedCandidate decl)

variable {Y : Scheme.{u}} (q : Y ⟶ T.left) (v : S.Vertex)

/-- Pull the actual execution at one vertex of Definition 8.5 to a
test scheme, with the originally indexed matrix groupoid as source. -/
def recordedAt :
    letI := M
    (Σ i, RecordedCandidate decl i) ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y) := by
  let u := (Quotient.functor S.NamedRelation).obj v
  letI := H
  let observe : (Σ i, RecordedCandidate decl i) ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
    { obj := fun D => ((rows).diagram D.1 D.2).obj u
      map := fun f => f.val.whole.hom.app u
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  exact @CategoryTheory.Functor.comp _ (M).toCategory _ (H).toCategory _ _
    (@CategoryTheory.Equivalence.functor _ _ (M).toCategory (H).toCategory
      (recordedMatrixEquivalence J decl)) (observe ⋙ nativePolynomialPullback q)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
