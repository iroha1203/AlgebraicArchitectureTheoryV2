import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMarked

/-! # Coordinates and marked scalar labels on the original affine tests -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))}

omit [CommRing R] in
/-- The three coordinate blocks of Definition 8.5 exhaust the affine readout. -/
private theorem same_entries (x : P.RawData R) (y : L.compile.RawData R)
    (hc : y.coefficients = x.coefficients) (hm : y.matrices = x.matrices)
    (hp : y.parameters = x.parameters) : y.coordinates = x.coordinates := by
  funext c
  rcases c with ⟨v, c⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩)
  · exact congrArg (fun z => z v c) hc
  · exact congrArg (fun z => z e s i j) hm
  · exact congrArg (fun z => z p i) hp

open PolynomialCandidateFullObject

/-- Read the same models, edges and parameter sections in their given
frames before and after adding the vertex equations. -/
private theorem raw_coordinates
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v)
      (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter,
      RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
        (M (P.parameterVertex p)).str.carrier (P.parameterSort p)) :
    (rawData L.compile M H frame parameter).coordinates =
    (rawData P M H frame parameter).coordinates := by
  apply L.same_entries
  · funext v
    dsimp only [rawData, PolynomialCandidateFullObject.model, compile, PolynomialDiagramSpec.theory]
  · rfl
  · rfl

variable (A : IndependentMarkedDiagram P T) {q : Spec (.of R) ⟶ T.left}

/-- No scalar, including any edge or parameter entry, is changed by compilation. -/
theorem frames_coordinates (a : A.OriginalAffineTest q) :
    (OriginalAffineTest.readout (L.mark A) (L.frames A a)).coordinates =
      (OriginalAffineTest.readout A a).coordinates := by
  let C := OriginalAffineTest.toFramedAffineChart A a
  exact L.raw_coordinates (A.affinePulledModel C) (A.affinePulledEdge C) C.frame (A.affineParameter C)

/-- The realization of a prescribed section is tested on the same coordinates. -/
theorem frames_allowed (a : A.OriginalAffineTest q) (d : OriginalExtraCoordinates P T) :
    OriginalAffineTest.Allowed (L.mark A) (L.frames A a) (L.labels d) ↔
      OriginalAffineTest.Allowed A a d := by
  unfold OriginalAffineTest.Allowed
  rw [L.frames_coordinates A a]
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
