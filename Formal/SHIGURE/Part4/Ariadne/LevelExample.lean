import Formal.SHIGURE.Part4.Ariadne.LevelData
import Formal.SHIGURE.Part4.Ariadne.VisibleHidden

/-! # Three leaves with identical cells at different nodes of Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Partition Level

/-- Three independently named leaves with exactly the same cells. -/
def tripleCover (_ : Fin 3) : Closed cells := Closed.whole cells

/-- This is a finite cover including the unique vertex. -/
theorem triple_covers : Closed.FiniteCover tripleCover :=
  ⟨inferInstance, fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩,
    fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩

/-- Combine the first two leaves and keep the third on its own. -/
def firstPair (x : Fin 3) : Bool := x == 2

/-- Even after grouping two leaves, the third one keeps their edge public. -/
theorem visible_at_pair :
    loopName true ∈ (region tripleCover {x | firstPair x = false}).edges ∧
    loopName true ∈ publicEdges hiddenLayout (external tripleCover {x | firstPair x = false}) :=
  ⟨(mem_region_edges_iff _ _ _).mpr ⟨0, rfl, trivial⟩,
    .inr ⟨⟨fun h => h, fun h => h⟩,
      (mem_external_iff _ _ _).mpr ⟨2, fun h => Bool.noConfusion h, trivial⟩⟩⟩

/-- The root contains that edge, and no other node sees it. -/
theorem internal_at_root :
    let A := {x : Fin 3 | (fun _ : Bool => ()) (firstPair x) = ()}
    loopName true ∈ (region tripleCover A).edges ∧
    loopName true ∈ internalEdges hiddenLayout (external tripleCover A) ∧
    loopName true ∉ publicEdges hiddenLayout (external tripleCover A) := by
  intro A
  have hi : loopName true ∈ internalEdges hiddenLayout (external tripleCover A) := by
    refine ⟨⟨fun h => h, fun h => h⟩, ?_⟩
    intro h
    obtain ⟨x, hx, _⟩ := (mem_external_iff _ _ _).mp h
    exact hx rfl
  exact ⟨(mem_region_edges_iff _ _ _).mpr ⟨0, rfl, trivial⟩, hi, exclusive _ _ _ hi⟩

end SHIGURE.Ariadne.ReferenceExample
