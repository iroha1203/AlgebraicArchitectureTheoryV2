import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionMovingTest

/-! # Testing simultaneous reconstruction in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
namespace Moving

/-- The map from the same section preserves its own constant. -/
theorem same (x : diagram.sections) :
    Checks (A := (point.build x).obj) (B := (point.build x).obj) (images.sheet x) where
  total f t := by
    refine ⟨(),t,fun _ i => ?_,trivial,?_⟩
    · cases i
    · exact (constant x f t).symm
  relation r := Empty.elim r
  quantity q := Empty.elim q
  partialOp p := Empty.elim p

/-- Choosing a different solution for the images breaks preservation. -/
theorem different :
    ∃ x y : diagram.sections,
      ¬ Checks (A := (point.build x).obj) (B := (point.build x).obj) (images.sheet y) := by
  let x : diagram.sections := ⟨fun _ => false,fun _ => rfl⟩
  let y : diagram.sections := ⟨fun _ => true,fun _ => rfl⟩
  refine ⟨x,y,fun h => ?_⟩
  obtain ⟨i,t,_,_,e⟩ := h.total () .empty
  exact Bool.false_ne_true (e.trans (constant x () t)).symm

/-- The theorem selects a single common solution and recovers its arrow. -/
theorem realized :
    ∃ x : diagram.sections, ∃! f : StructureMap (point.build x).obj (point.build x).obj,
      ∀ i k (p : k ∈ (Set.univ : Set (Σ _ : theory.signature.SortType, Bool))),
        f.onSort k.1 k.2 = images.sheet x i k p := by
  haveI : ∀ i, Nonempty (diagram.obj i) := fun _ => ⟨true⟩
  haveI : ∀ i, Finite (diagram.obj i) := fun _ => inferInstanceAs (Finite Bool)
  obtain ⟨x,_,_,h⟩ := together point point images (fun _ => ⟨(),trivial⟩) same
  exact ⟨x,h⟩

end Moving

end SHIGURE.Solutions
