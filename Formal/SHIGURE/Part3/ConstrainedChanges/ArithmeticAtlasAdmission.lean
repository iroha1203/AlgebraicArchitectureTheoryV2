import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasExtra
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasCriterion

/-! # Independent admission on the whole base in Theorem 8.6 -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))}

variable (A : IndependentMarkedDiagram P T) (d : OriginalExtraCoordinates P T)

/-- The arithmetic locus is cut out on the original diagram by actual
sheaf Laws. The original extra conditions need only their original
witnessing cover. Neither a global frame nor a candidate is required. -/
theorem admits_iff :
    (L.mark A).admitsMarkedAtlas (L.labels d) ↔ A.admitsMarkedAtlas d ∧ L.SheafHolds A := by
  constructor
  · rintro ⟨U, b, h⟩
    let a : ∀ i, A.OriginalAffineTest (U.f i) := fun i => (L.frames A).symm (b i)
    have e (i) : L.frames A (a i) = b i := (L.frames A).apply_symm_apply _
    have hc (i) := (L.frames_extra A (a i)).mp ((e i).symm ▸ (h i).2)
    exact ⟨⟨U, a, fun i =>
      ⟨(L.frames_allowed A (a i) d).mp ((e i).symm ▸ (h i).1), (hc i).1⟩⟩,
      (L.sheafHolds_iff_atlas A U).mpr (fun i => (hc i).2)⟩
  · rintro ⟨⟨U, a, h⟩, hL⟩
    exact ⟨U, fun i => L.frames A (a i), fun i =>
      ⟨(L.frames_allowed A (a i) d).mpr (h i).1,
        (L.frames_extra A (a i)).mpr ⟨(h i).2, L.pulledHolds_of_sheafHolds A _ hL⟩⟩⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
