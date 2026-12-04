import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredChartRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredChartComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITerms

/-! # The candidate presentation with its authored operation support -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- The polynomial generator data and the independently declared chart
operations. Coordinate expressions in generator replacements use the fixed
charts without declaring new primitive operations. -/
structure WithAuthoredCharts (V : VertexSignatures) (k : Type u) [CommRing k] where
  base : Declarations V k
  charts : V.AuthoredCharts k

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

open CategoryTheory PolynomialDiagramSchema PolynomialRules

/-- The structural conditions of the original polynomial and declared chart data. -/
def StructureHolds (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  L.base.StructureHolds c A ∧ L.charts.Holds c A

/-- Expose the completed domain before applying the additional constraints. -/
theorem semantic_iff_structure (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible L.presentation c A ↔ L.StructureHolds c A ∧ L.base.Additional c A := by
  rw [L.semantic_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- The selected chart rows transport by the very same ambient comparison
which transports the underlying original conditions. -/
theorem structure_of_comparison (c : k →+* R)
    {A B : SemanticObject (rawPresentation V.signature k) c}
    (g : A ⟶ B) (h : L.StructureHolds c A.val) : L.StructureHolds c B.val := by
  have comparison : SemanticComparison A.val B.val := g
  exact ⟨L.base.structure_of_comparison c g h.1, L.charts.holds_of_comparison c comparison h.2⟩

/-- Compare the extra equations and units on the complete structural domain. -/
def AdditionalInvariant (c : k →+* R) : Prop :=
  ∀ (A B : SemanticObject (rawPresentation V.signature k) c),
    L.StructureHolds c A.val → L.StructureHolds c B.val → (A ⟶ B) →
      (L.base.Additional c A.val ↔ L.base.Additional c B.val)

/-- Transport admissibility along an ambient semantic comparison. The comparison preserves the
structural conditions, and `extras` transports the additional equations and unit conditions. -/
theorem admissible_of_comparison (c : k →+* R) (extras : L.AdditionalInvariant c)
    {A B : SemanticObject (rawPresentation V.signature k) c} (g : A ⟶ B)
    (h : SemanticAdmissible L.presentation c A.val) : SemanticAdmissible L.presentation c B.val := by
  obtain ⟨sa, ha⟩ := (L.semantic_iff_structure c A.val).mp h
  have sb := L.structure_of_comparison c g sa
  exact (L.semantic_iff_structure c B.val).mpr ⟨sb, (extras A B sa sb g).mp ha⟩

/-- The assembly domain retains the original unit inverses and includes
all declared chart preservation conditions. -/
theorem syntax_iff (c : k →+* R) (A : SyntaxData V.signature R) (t : Fin L.base.unitCount → R) :
    SyntaxAdmissible L.presentation c A t ↔
      (L.StructureHolds c A.evaluate ∧ L.base.Additional c A.evaluate) ∧
        ∀ i, t i * MvPolynomial.eval₂ c A.slot (L.base.units i) = 1 := by
  constructor
  · intro h
    exact ⟨(L.semantic_iff_structure c A.evaluate).mp
      (evaluate_admissible L.presentation c ⟨A, t, h⟩), h.2.2.2.2⟩
  · rintro ⟨h, hinv⟩
    let candidate : SemanticObject L.presentation c :=
      ⟨A.evaluate, (L.semantic_iff_structure c A.evaluate).mpr h⟩
    have d := (extractObject L.presentation c candidate).admissible
    change SyntaxAdmissible L.presentation c A.evaluate.coefficients _ at d
    rw [coefficients_evaluate] at d
    exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, hinv⟩

/-- The actual rules are sound, comparison invariant, and recover the
original candidates with all their authored chart declarations. -/
theorem generated_evaluation (c : k →+* R) (extras : L.AdditionalInvariant c) :
    (∀ A, SemanticAdmissible L.presentation c A ↔ L.StructureHolds c A ∧ L.base.Additional c A) ∧
    (∀ A t, SyntaxAdmissible L.presentation c A t ↔
      (L.StructureHolds c A.evaluate ∧ L.base.Additional c A.evaluate) ∧
      ∀ i, t i * MvPolynomial.eval₂ c A.slot (L.base.units i) = 1) ∧
    LocallySound (data L.presentation c) (predicates L.presentation c) ∧
    ComparisonInvariant (data L.presentation c) (predicates L.presentation c) ∧
    (ruleEvaluation L.presentation c).IsEquivalence := by
  refine ⟨L.semantic_iff_structure c, L.syntax_iff c, locallySound L.presentation c, ?_,
    ruleEvaluation_isEquivalence L.presentation c⟩
  intro A B g
  exact ⟨L.admissible_of_comparison c extras (A := A.raw) (B := B.raw) g,
    L.admissible_of_comparison c extras (A := B.raw) (B := A.raw) (Groupoid.inv g)⟩

end WithAuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations
