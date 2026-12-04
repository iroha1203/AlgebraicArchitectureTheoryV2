import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives

/-! # Reference squares of the original named coordinate operations -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open PolynomialDiagramSchema

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable (C : V.ChartDeclarations)

/-- At every fixed vertex, each actually named readout has one scalar square. -/
abbrev ReferenceReadIndex :=
  Σ v : V.FixedVertex, Σ s : V.RetainedChart v.val,
    {j : Fin (V.rank s.val.val) // C.includes (.inl ⟨s, j⟩)}

/-- An actually named assembly at a fixed vertex has a vector square. -/
abbrev ReferenceAssembleIndex :=
  Σ v : V.FixedVertex, {s : V.RetainedChart v.val // C.includes (.inr s)}

/-- Assembly contributes one condition for every output coordinate. -/
abbrev ReferenceChartRowIndex :=
  ReferenceReadIndex C ⊕ (Σ a : ReferenceAssembleIndex C, Fin (V.rank a.2.val.val.val))

private def referenceChartComponentRow (v : V.FixedVertex) (s : V.RetainedChart v.val)
    (j : Fin (V.rank s.val.val)) : ScalarEquation V.signature k :=
  ⟨_, (V.frame v s.val).term (fun i => .variable i) j, .variable j⟩

/-- The readout and assembly squares use the current candidate's frame
against the original operation in the reference coordinates. -/
def referenceChartRow : ReferenceChartRowIndex C → ScalarEquation V.signature k
  | .inl ⟨v, s, j⟩ => referenceChartComponentRow v s j.val
  | .inr ⟨⟨v, s⟩, j⟩ => referenceChartComponentRow v s.val j

/-- The candidate frame intertwines one named chart component. -/
def ReferenceChartComponentHolds (v : V.FixedVertex) (s : V.RetainedChart v.val)
    (j : Fin (V.rank s.val.val)) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank s.val.val) → T),
    ((V.frame v s.val).natural A).run x j = x j

/-- Reference preservation tests exactly the original named operations. -/
def referenceChartsHold (A : SemanticData V.signature R) : Prop :=
  (∀ i : ReferenceReadIndex C, ReferenceChartComponentHolds i.1 i.2.1 i.2.2.val A) ∧
  ∀ i : ReferenceAssembleIndex C, ∀ j, ReferenceChartComponentHolds i.1 i.2.val j A

private theorem referenceChartComponentRow_iff (c : k →+* R) (A : SemanticData V.signature R)
    (v : V.FixedVertex) (s : V.RetainedChart v.val) (j : Fin (V.rank s.val.val)) :
    (referenceChartComponentRow v s j).Holds c A ↔ ReferenceChartComponentHolds v s j A := by
  simp only [referenceChartComponentRow, PolynomialDiagramSchema.ScalarEquation.Holds,
    ReferenceChartComponentHolds, FrameAt.term_eval, SemanticData.eval]
  rfl

/-- The same scalar rows detect the independent frame conditions. -/
theorem referenceChartRows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ i, (referenceChartRow C i).Holds c A) ↔ referenceChartsHold C A := by
  constructor
  · intro h
    exact ⟨fun i => (referenceChartComponentRow_iff c A i.1 i.2.1 i.2.2.val).mp (h (.inl i)),
      fun i j => (referenceChartComponentRow_iff c A i.1 i.2.val j).mp (h (.inr ⟨i, j⟩))⟩
  · rintro ⟨read, assemble⟩ (i | ⟨i, j⟩)
    · exact (referenceChartComponentRow_iff c A i.1 i.2.1 i.2.2.val).mpr (read i)
    · exact (referenceChartComponentRow_iff c A i.1 i.2.val j).mpr (assemble i j)

private theorem referenceChartComponent_of_comparison {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (v : V.FixedVertex) (s : V.RetainedChart v.val)
    (j : Fin (V.rank s.val.val)) (h : ReferenceChartComponentHolds v s j A) :
    ReferenceChartComponentHolds v s j B := by
  intro T _ _ x
  have comm := (V.frame v s.val).natural_comm g x
  rw [g.fixedSort s.val.val s.property, LinearEquiv.refl_apply] at comm
  exact (congrFun comm j).trans (h T x)

/-- Full candidate comparisons transport the original chart reference squares. -/
theorem referenceChartsHold_of_comparison {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (h : referenceChartsHold C A) :
    referenceChartsHold C B :=
  ⟨fun i => referenceChartComponent_of_comparison g i.1 i.2.1 i.2.2.val (h.1 i),
    fun i j => referenceChartComponent_of_comparison g i.1 i.2.val j (h.2 i j)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
