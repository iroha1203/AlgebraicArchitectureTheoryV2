import Formal.SHIGURE.Part4.Ariadne.ParallelInputData
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Fixed operations and permissions in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

/-- Finiteness holds before selecting the fixed edges. -/
theorem finite_cells : cells.IsFinite where
  vertices := by
    let f : Bool → Vertex := fun i => if i then .t else .s
    apply Finite.of_surjective f
    rintro (_|_)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  edges := by
    let f : Option Bool → Edge Vertex := fun i => i.elim e side
    apply Finite.of_surjective f
    intro d
    rcases edges d with rfl | ⟨i,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩
  faces := by change Finite Bool; infer_instance
  triples := by change Finite Empty; infer_instance

/-- Both vertices and exactly the two side edges are fixed. -/
def fixed : Closed cells where
  vertices := Set.univ
  edges := Set.range side
  faces := ∅
  triples := ∅
  edge _ _ := ⟨trivial,trivial⟩
  face _ h := h.elim
  triple _ h := h.elim

/-- No candidate requires extra permission. -/
def design : Layout cells where
  P := fixed
  candidates := ∅
  outside _ h := h.elim

/-- The only scope is empty. -/
theorem scope_empty (S : Set design.Candidate) : S = ∅ :=
  Set.eq_empty_of_forall_notMem fun d => d.property.elim

/-- The remaining operation is always allowed. -/
theorem always (d : Edge Vertex) : d ∈ design.always ↔ d = e := by
  rcases edges d with rfl | ⟨i,rfl⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨fun ⟨i,h⟩ => side_ne i h, fun h => h.elim⟩⟩
  · exact ⟨fun h => (h.1 ⟨i,rfl⟩).elim,fun h => (side_ne i h).elim⟩

/-- Forget the fixed operations but retain both comparisons. -/
def released : Closed cells where
  vertices := ∅
  edges := ∅
  faces := ∅
  triples := ∅
  edge _ h := h.elim
  face _ h := h.elim
  triple _ h := h.elim

end SHIGURE.Ariadne.ParallelEdges
