import Formal.SHIGURE.Part4.Ariadne.ReassembleData
import Formal.SHIGURE.Part4.Ariadne.VisibleHidden
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # A shared edge becomes internal in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Reassemble
universe u
variable (k : Type u) [Field k]

/-- The two identical children see one another on every edge. -/
def exposedChart : Chart k hiddenLayout (frame (1 : Multiplicative k)) := by
  letI := scalar_finite k
  exact generate k (scalar_linear k) hiddenLayout (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) cells_isFinite (Closed.whole cells) Set.univ

/-- Two copies cover the parent but no other member sees the parent. -/
theorem exposed_union :
    Closed.union (fun _ : Bool => (exposedChart k).U) = (hiddenChart k).U := by
  apply Closed.ext <;> simp only [Closed.union, Set.iUnion_const] <;> rfl

/-- The second loop is public on each child, then private on the parent. -/
theorem now_internal :
    loopName true ∈ Partition.publicEdges hiddenLayout (exposedChart k).O ∧
    loopName true ∈ Partition.internalEdges hiddenLayout (hiddenChart k).O ∧
    loopName true ∉ Partition.publicEdges hiddenLayout (hiddenChart k).O := by
  have ht : loopName true ∈ Partition.internalEdges hiddenLayout (hiddenChart k).O :=
    ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
  exact ⟨.inr ⟨ht.1, trivial⟩, ht, Partition.exclusive _ _ _ ht⟩

/-- Both loops have the specified actual operation, with no permissions needed. -/
def privatePlan (a : k) :
    Regional.Scoped (frame (1 : Multiplicative k)) hiddenLayout (hiddenChart k).U ∅ :=
  ⟨constantLoops (Multiplicative.ofAdd a), fun d => False.elim d.property⟩

/-- The children detect different common labels even when the parent
has no public entries. -/
theorem exposed_detect (a b : k) :
    let F := children (fun _ : Bool => exposedChart k) (fun _ _ _ => Set.Subset.rfl)
      (exposed_union k) ∅
    F.obj (privatePlan k a) = F.obj (privatePlan k b) ↔ a = b := by
  intro F
  constructor
  · intro h
    have eq := congrArg (fun t : Glue (fun _ : Bool => exposedChart k) ∅ =>
      ((exposedChart k).get.obj (t.point true)).op (loopName false)) h
    have read (r : k) :
        ((exposedChart k).get.obj ((F.obj (privatePlan k r)).point true)).op (loopName false) =
          Multiplicative.ofAdd r := by
      have e := get_child (fun _ : Bool => exposedChart k) (exposed_union k) (privatePlan k r) true
      exact (congrArg (fun A => A.op (loopName false)) e).trans
        ((privatePlan k r).obj.restrict_op (Regional.inside _ (exposed_union k) true)
          ⟨loopName false, trivial⟩)
    exact congrArg Multiplicative.toAdd ((read a).symm.trans (eq.trans (read b)))
  · rintro rfl
    rfl

end SHIGURE.Ariadne.ReferenceExample
