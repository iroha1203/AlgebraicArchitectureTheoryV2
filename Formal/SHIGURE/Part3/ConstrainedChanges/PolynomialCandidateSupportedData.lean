import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedReadout

/-! # Restriction of the scalar readout in Theorem 8.6

## Implementation notes

Use the coordinate equivalence of the supported translations to select
the complete array of Definition 8.5. Working directly with raw data
keeps the statement applicable to affine tests with independent fixed
identifications. The strict fixed reduct of a semantic diagram would
require a particular choice of frames.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (x : P.RawData R)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us
local notation "indices" => selectedCoordinateEquiv P U trees closed

/-- Theorem 8.6, step 5. The translation trees of Construction 7.5 and
the retained fixed and extra supports of Definition 8.5 specify the
target. Each coefficient, matrix entry or parameter is read at its
original index, before imposing any equations on the array. -/
def selectedRawData : (Qctx).RawData R :=
  ((Qctx).rawCoordinateEquiv R).symm (fun j => x.coordinates ((indices).symm j).val)

local notation "selected" => selectedRawData P U trees closed fs ft fq es us x

/-- API for Theorem 8.6. Under the supports of Construction 7.5 and
Definition 8.5, the selected array has the prescribed value at every
target coordinate, including any label used by a fixed declaration. -/
theorem selectedRawData_coordinates :
    (selected).coordinates = fun j => x.coordinates ((indices).symm j).val :=
  ((Qctx).rawCoordinateEquiv R).apply_symm_apply _

/-- API for Theorem 8.6. Each original index retained by Construction
7.5 has exactly its initial scalar in the supported array of Definition
8.5, independently of membership in the additional locus. -/
theorem selectedRawData_entry (c : retainedDiagramCoordinates P U) :
    (selected).coordinates (indices c) = x.coordinates c.val := by
  rw [selectedRawData_coordinates]
  exact congrArg (fun i : retainedDiagramCoordinates P U => x.coordinates i.val)
    ((indices).symm_apply_apply c)

/-- API for Theorem 8.6. For the supports of Construction 7.5 and
Definition 8.5, testing all retained entries characterizes the whole
selected array, so a separate affine readout can be compared to it. -/
theorem selectedRawData_eq_of_entries (y : (Qctx).RawData R)
    (h : ∀ c : retainedDiagramCoordinates P U, y.coordinates (indices c) = x.coordinates c.val) :
    y = selected := by
  apply ((Qctx).rawCoordinateEquiv R).injective
  funext j
  obtain ⟨c, rfl⟩ := (indices).surjective j
  exact (h c).trans (selectedRawData_entry P U trees closed fs ft fq es us x c).symm

/-- Theorem 8.6, step 5. In every commutative coefficient algebra of
Definition 8.5, retaining the variable support of a polynomial suffices
for its evaluation to commute with the restriction of Construction 7.5. -/
theorem selectedRawData_aeval [CommRing R] [Algebra k R] (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    aeval (selected).coordinates (selectedDiagramPolynomial P U trees closed p support) =
      aeval x.coordinates p := by
  have values : (fun c => aeval (selected).coordinates
      (selectedDiagramCoordinateRead P U trees closed c)) =
      fun c : retainedDiagramCoordinates P U => x.coordinates c.val := by
    funext c
    rw [selectedCoordinate_X, aeval_X]
    exact selectedRawData_entry P U trees closed fs ft fq es us x c
  refine (aeval_bind₁ (selected).coordinates (selectedDiagramCoordinateRead P U trees closed)
    (retainedPolynomial (retainedDiagramCoordinates P U) p support)).trans ?_
  rw [values, retainedPolynomial_aeval]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
