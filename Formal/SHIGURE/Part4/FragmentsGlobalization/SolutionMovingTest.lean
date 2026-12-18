import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTogether

/-! # Two solutions with different operations in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries

namespace Moving

/-- A theory with one named constant. -/
def theory : Theory where
  signature :=
    { SortType := Unit
      Total := Unit
      Partial := Empty
      Quantity := Empty
      Rel := Empty
      totalArity := fun _ => ⟨[],()⟩
      partialArity := Empty.elim
      quantityArity := Empty.elim
      relInputs := Empty.elim }
  LawName := Empty
  law := Empty.elim

/-- A single stage with two choices of the constant. -/
def diagram : Unitᵒᵖ ⥤ Type := (CategoryTheory.Functor.const _).obj Bool

/-- The constants vary on one fixed Boolean carrier. -/
def point : Endpoint diagram theory (fun _ => Bool) where
  keys _ := Set.univ
  covers _ := ⟨(),trivial⟩
  answers :=
    { inc := fun _ _ _ => trivial
      data := fun _ b k _ => by
        cases k with
        | total => exact b
        | relation r => exact Empty.elim r
        | partialOp p => exact Empty.elim p
        | quantity q => exact Empty.elim q
      cut := by
        intro i j f b k p
        cases k <;> rfl }
  tests _ l := Empty.elim l

/-- The state map is constant at the solution's own value. -/
def images : Records diagram (fun _ : Σ _ : theory.signature.SortType, Bool => Bool)
    (fun _ => Set.univ) where
  inc _ _ _ := trivial
  data _ b _ _ := b
  cut _ _ _ _ := rfl

/-- Read the value back from the recovered model. -/
theorem constant (x : diagram.sections)
    (f : theory.signature.Total) (t : Assignment (point.build x).obj.carrier
      (theory.signature.totalArity f).inputs) :
    (point.build x).obj.total f t = x.val (op ()) :=
  point.realizes x () (.total f t) trivial

end Moving

end SHIGURE.Solutions
