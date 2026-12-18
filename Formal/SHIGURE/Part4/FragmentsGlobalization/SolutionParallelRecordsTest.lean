import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecords

/-! # Parallel solution transitions in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
namespace Test

/-- In any shape, including filtered shapes, two transitions can give
distinct solutions with the same recorded answers. Such a choice cannot
belong to a section of the original solution diagram. -/
theorem parallel_conflict {I : Type w} [Category.{z} I]
    {F : Iᵒᵖ ⥤ Type t} {K : Type u} {E : K → Type v} {S : I → Set K}
    (r : Records F E S) {i j : I} (a b : i ⟶ j) (y : F.obj (op j))
    (h : F.map a.op y ≠ F.map b.op y) :
    r.data i (F.map a.op y) = r.data i (F.map b.op y) ∧
    ¬ ∃ x : F.sections, x.val (op j) = y := by
  constructor
  · funext k p
    exact (r.cut a y k p).trans (r.cut b y k p).symm
  · rintro ⟨x,rfl⟩
    exact h ((x.property a.op).trans (x.property b.op).symm)

end Test

end SHIGURE.Solutions
