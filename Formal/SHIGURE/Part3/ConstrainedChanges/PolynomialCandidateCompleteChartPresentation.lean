import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredChartRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITerms

/-! # The candidate presentation with its authored operation support -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- The original polynomial input and the chart operations required by
its translated operation language. Replacements of all authored chart
operations are themselves in that language. -/
structure WithAuthoredCharts (V : VertexSignatures) (k : Type u) [CommRing k] where
  base : Declarations V k
  charts : V.AuthoredCharts k
  primitive_support (i : V.PreservationIndex) : charts.declared.supports (base.translation i).toPartI

namespace WithAuthoredCharts

variable (L : WithAuthoredCharts V k)

/-- Generate the original polynomial candidate with the authored chart
squares as further original preservation rows on the same slots. -/
def presentation : Presentation V.signature k :=
  L.base.presentation.appendEquations L.charts.row

/-- The chart rows test exactly the stated independent natural squares. -/
theorem semantic_iff (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible L.presentation c A ↔
      (L.base.StructureHolds c A ∧ L.base.Additional c A) ∧ L.charts.Holds c A := by
  rw [presentation, Presentation.semanticAdmissible_append_iff, L.base.semantic_iff, L.charts.rows_iff]

/-- The whole candidate evaluates on the original vertex models and retains
all original native and scalar Law data from the base presentation. -/
def baseCandidate (c : k →+* R) (A : SemanticObject L.presentation c) :
    SemanticObject L.base.presentation c :=
  ⟨A.val, (L.base.semantic_iff c A.val).mpr ((L.semantic_iff c A.val).mp A.property).1⟩

/-- Read the original authored chart squares of the same candidate. -/
theorem chartsHold (c : k →+* R) (A : SemanticObject L.presentation c) : L.charts.Holds c A :=
  ((L.semantic_iff c A.val).mp A.property).2

end WithAuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations
