import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMarkedEntries
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPulledCoefficients
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraInvariant

/-! # The extra locus with arithmetic Laws on any affine test

Theorem 8.6 uses invariance of the original constraints under the
allowed changes of frame. The additional coefficient equations are
automatically invariant because they express a condition on the pulled
models before a frame is chosen.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))}

/-- Split the extra conditions of Definition 8.5 along equality of the
coordinate arrays. Only the equation list has changed. -/
private theorem compiled_raw [Algebra k R] (x : P.RawData R) (y : L.compile.RawData R)
    (h : y.coordinates = x.coordinates) :
    y.OriginalExtraConditions ↔ x.OriginalExtraConditions ∧ L.Coefficients x := by
  constructor
  · intro a
    have hc := (L.compile_iff x).mp (fun i => h ▸ a.equation i)
    exact ⟨⟨hc.1, fun i => h ▸ a.unit i⟩, hc.2⟩
  · rintro ⟨a, hc⟩
    exact ⟨fun i => h.symm ▸ (L.compile_iff x).mpr ⟨a.equation, hc⟩ i,
      fun i => h.symm ▸ a.unit i⟩

variable (A : IndependentMarkedDiagram P T) {q : Spec (.of R) ⟶ T.left}

/-- Separate the frame-independent arithmetic Laws from all original
extra equations and unit conditions on the same scalar arrays. -/
theorem frames_extra (a : A.OriginalAffineTest q) :
    OriginalAffineTest.ExtraConditions (L.mark A) (L.frames A a) ↔
    OriginalAffineTest.ExtraConditions A a ∧ L.PulledHolds A q := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact (L.compiled_raw _ _ (L.frames_coordinates A a)).trans
    (and_congr_right' (L.coefficients_iff_pulled A a))

/-- The old comparison condition of Definition 8.5 supplies the entire
invariance needed by the recorded inverse and descent constructions. -/
theorem frames_invariant (d : OriginalExtraCoordinates P T)
    (h : A.OriginalAllowedExtrasInvariant d) :
    (L.mark A).OriginalAllowedExtrasInvariant (L.labels d) := by
  intro R _ q x y
  obtain ⟨a, rfl⟩ := (L.frames (q := q) A).surjective x
  obtain ⟨b, rfl⟩ := (L.frames (q := q) A).surjective y
  rw [L.frames_allowed, L.frames_allowed, L.frames_extra, L.frames_extra]
  intro ha hb
  exact and_congr_left' (h R q a b ha hb)

end SHIGURE.ConstrainedChanges.DiagramLaws
