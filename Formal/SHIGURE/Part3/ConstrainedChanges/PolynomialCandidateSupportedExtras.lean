import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-! # Equations and inverse records under supported context restriction

## Implementation notes

Theorem 8.6 restricts the original coordinates while retaining the
polynomials of Definition 8.5 on their supports. Their values therefore
agree in the two readouts. Using just comparison invariance of the unit
test would establish invertibility without identifying the inverse entry.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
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
local notation "selected" => selectedRawData P U trees closed fs ft fq es us x

variable [Algebra k R]

/-- Theorem 8.6, step 5. For every coefficient algebra of Definition 8.5
and every supported restriction of Construction 7.5, the original
equations and unit conditions hold exactly when the selected ones do. -/
theorem selectedRawData_extra_iff :
    (selected).OriginalExtraConditions ↔ x.OriginalExtraConditions := by
  have equation (i : P.EquationName) :
      aeval (selected).coordinates ((Qctx).extraEquation i) =
        aeval x.coordinates (P.extraEquation i) :=
    selectedRawData_aeval P U trees closed fs ft fq es us x _ (es i)
  have unit (i : P.UnitName) :
      aeval (selected).coordinates ((Qctx).unitValue i) =
        aeval x.coordinates (P.unitValue i) :=
    selectedRawData_aeval P U trees closed fs ft fq es us x _ (us i)
  constructor
  · intro h
    exact ⟨fun i => (equation i).symm.trans (h.equation i),
      fun i => (congrArg IsUnit (unit i)).mp (h.unit i)⟩
  · intro h
    exact ⟨fun i => (equation i).trans (h.equation i),
      fun i => (congrArg IsUnit (unit i)).mpr (h.unit i)⟩

/-- Candidate API for Theorem 8.6. The variable supports retained by
Construction 7.5 and Definition 8.5 ensure that the supplied inverse
entries still solve the selected unit equations over the same algebra. -/
def selectedRawData_witness (w : x.OriginalExtraWitness) :
    (selected).OriginalExtraWitness where
  equation := ((selectedRawData_extra_iff P U trees closed fs ft fq es us x).mpr w.conditions).equation
  inverse := w.inverse
  inverse_mul i :=
    (congrArg (w.inverse i * ·)
      (selectedRawData_aeval P U trees closed fs ft fq es us x (P.unitValue i) (us i))).trans
        (w.inverse_mul i)

/-- Theorem 8.6, steps 3 and 5. If an independently read array agrees
on the entries retained by Construction 7.5, the uniqueness of the
inverse variables of Definition 8.5 recovers every original inverse,
even when the two records were constructed separately. -/
theorem selectedRawData_inverse (y : (Qctx).RawData R)
    (h : ∀ c : retainedDiagramCoordinates P U, y.coordinates (indices c) = x.coordinates c.val)
    (w : x.OriginalExtraWitness) (z : y.OriginalExtraWitness) (i : P.UnitName) :
    z.inverse i = w.inverse i := by
  have eq := selectedRawData_eq_of_entries P U trees closed fs ft fq es us x y h
  subst y
  exact congrArg (fun a : (selected).OriginalExtraWitness => a.inverse i)
    (z.unique (selectedRawData_witness P U trees closed fs ft fq es us x w))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
