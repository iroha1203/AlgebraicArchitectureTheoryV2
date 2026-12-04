import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredChartRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIComparisons

/-! # Authored chart rows transport along the original comparisons -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {v : Fin V.vertexCount} {k R T : Type u}
variable [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {A B : SemanticData V.signature R}

namespace AuthoredCharts

variable (C : V.AuthoredCharts k)

private theorem readSquare_of_comparison (c : k →+* R) (m : SemanticComparison A B) (i : C.ReadIndex)
    (h : C.ReadSquare c A i) : C.ReadSquare c B i := by
  intro S _ _ x
  let s := i.2.1.val
  let t := C.read i.1 i.2.1 i.2.2.val i.2.2.property
  let H := V.component i.1 s
  let Γ := [V.vectorSort (V.target i.1) (V.onSort i.1 s)]
  let e : Assignment (V.partICarrier (V.target i.1) S) Γ :=
    Assignment.cons ((H.natural A).run x) Assignment.empty
  have sourceFixed := partIComparison_fixedCarrier_apply m s.val i.2.1.property x
  have mapped : e.map (partIComparisonCarrier (T := S) m) =
      Assignment.cons ((H.natural B).run x) Assignment.empty := by
    have same := H.comm m x
    rw [sourceFixed] at same
    dsimp only [e]
    rw [Assignment.map_cons, Assignment.map_empty]
    exact congrArg (fun y => (Assignment.cons y Assignment.empty :
      Assignment (V.partICarrier (V.target i.1) S) Γ)) same
  have output := partIComparison_value_comm (T := S) c m t e
  exact (h S x).trans (output.trans (congrArg (t.totalValue (partIStructure c B)) mapped))

private theorem assembleSquare_of_comparison (c : k →+* R) (m : SemanticComparison A B)
    (i : C.AssembleIndex) (h : C.AssembleSquare c A i) : C.AssembleSquare c B i := by
  intro S _ _ x
  let s := i.2.val.val
  let t := C.assemble i.1 i.2.val i.2.property
  let H := V.component i.1 s
  let Γ := fun _ : Fin (V.rank s.val) => (none : V.PartISort (V.target i.1))
  let e : Assignment (V.partICarrier (V.target i.1) S) (finContext Γ) :=
    finAssignment Γ x
  have mapped : e.map (partIComparisonCarrier (T := S) m) = e := by
    let y := e.map (partIComparisonCarrier (T := S) m)
    calc
      y = finAssignment Γ (fun j => y (finVar Γ j)) := (finAssignment_extract Γ y).symm
      _ = finAssignment Γ (fun j => e (finVar Γ j)) := rfl
      _ = e := finAssignment_extract Γ e
  have sourceFixed := partIComparison_fixedCarrier_apply m s.val i.2.val.property x
  have moved := H.comm m x
  rw [sourceFixed] at moved
  have output := (partIComparison_value_comm (T := S) c m t e).trans
    (congrArg (t.totalValue (partIStructure c B)) mapped)
  exact moved.symm.trans ((congrArg (m.onCarrier (S := S) (V.onSort i.1 s).val) (h S x)).trans output)

/-- The authored preservation families use the same comparison maps as
the original candidate presentation. -/
theorem holds_of_comparison (c : k →+* R) (m : SemanticComparison A B) (h : C.Holds c A) :
    C.Holds c B :=
  ⟨fun i => C.readSquare_of_comparison c m i (h.1 i),
    fun i => C.assembleSquare_of_comparison c m i (h.2 i)⟩

end AuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
