import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelection
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRecordedTests

/-! # Dropping vertex Law names on a given marked diagram

## Implementation notes

Theorem 8.6 permits removing a Law even if its polynomial happens to
coincide with a retained one. Keep the original diagram and its affine
frames and perform selection on the given names in Definition 8.5.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} (L : DiagramLaws P)
  (K : ∀ v, Set (L.Name v)) (d : OriginalExtraCoordinates P T)

local notation "M" => select L K

/-- Inclusion of the chosen names preserves validity of the original
polynomial equations on all test schemes. -/
theorem sheafHolds_select (A : IndependentMarkedDiagram P T) (h : L.SheafHolds A) :
    (M).SheafHolds A := fun v i => h v i.val

/-- Selection imposes no new test on the original marked diagram. -/
theorem select_admits (A : IndependentMarkedDiagram L.compile T)
    (h : A.admitsMarkedAtlas (L.labels d)) :
    ((M).mark (L.unmark A)).admitsMarkedAtlas ((M).labels d) := by
  have a := (L.admits_iff (L.unmark A) d).mp h
  exact ((M).admits_iff (L.unmark A) d).mpr ⟨a.1, L.sheafHolds_select K _ a.2⟩

variable (A : IndependentMarkedDiagram P T)
  {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- Every prescribed chart remains valid in the same frame after selection.
This is stronger than mere existence of some new admissible atlas. -/
theorem frames_select (a : A.OriginalAffineTest q)
    (h : (L.mark A).HasOriginalExtrasOn (L.labels d) (L.frames A a)) :
    ((M).mark A).HasOriginalExtrasOn ((M).labels d) ((M).frames A a) := by
  have hL := (L.frames_extra A a).mp h.2
  exact ⟨((M).frames_allowed A a d).mpr ((L.frames_allowed A a d).mp h.1),
    ((M).frames_extra A a).mpr ⟨hL.1, fun v i => hL.2 v i.val⟩⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
