import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphReach

/-! # Two vertices joined by a single directed edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph.Test

/-- A single arrow from false to true. -/
def single : Graph Bool Unit := ⟨fun _ => false, fun _ => true⟩

/-- Incidence retains the orientation of the single edge. -/
theorem directed : single.arrow Set.univ false true := ⟨(),trivial,rfl,rfl⟩

/-- Symmetric reachability does not reverse the original directed edge. -/
theorem no_reverse : ¬ single.arrow Set.univ true false := by
  rintro ⟨_,_,h,_⟩
  exact Bool.false_ne_true h

/-- Retaining all cells is closed. -/
theorem closed : single.Closed Set.univ := fun _ _ => ⟨trivial,trivial⟩

/-- An isolated edge without its endpoints is not closed. -/
theorem missing : ¬ single.Closed {Sum.inr ()} :=
  fun h => nomatch (h () rfl).1

/-- The endpoints are disconnected upon deletion of the only edge. -/
theorem separated : ¬single.Reach (Set.univ \ {Sum.inr ()}) false true := by
  intro h
  have e := propagate id (fun e he => (he.2 (by cases e; rfl)).elim) h
  exact Bool.false_ne_true e

/-- The whole directed edge is an undirected tree. -/
theorem tree : single.Tree Set.univ := by
  have h := across (G := single) (A := Set.univ) (e := ()) trivial
  refine ⟨⟨false,trivial⟩,?_,fun _ _ => separated⟩
  rintro (_|_) (_|_) _ _
  · exact .refl _
  · exact h
  · exact .symm _ _ h
  · exact .refl _

/-- The graph on just the two vertices is not connected. -/
theorem disconnected : ¬single.Connected (Set.univ \ {Sum.inr ()}) := by
  intro h
  exact separated (h false true ⟨trivial,fun e => nomatch e⟩ ⟨trivial,fun e => nomatch e⟩)

/-- Replacing the target with the source destroys the tree property. -/
theorem loop : ¬(Graph.mk (fun _ : Unit => false) (fun _ => false)).Tree Set.univ :=
  fun h => not_loop h (e := ()) trivial rfl

end Graph.Test

end SHIGURE.Rotation
