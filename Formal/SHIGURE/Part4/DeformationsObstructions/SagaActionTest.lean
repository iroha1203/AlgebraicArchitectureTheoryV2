import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTestData

/-! # Generator equivariance matters even with the same relations and equations -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Test
variable (A : Cᵒᵖ)

/-- A realization reading one period at every generator really kills all relations. -/
theorem kills (g : (collapse C).Word A) : (period C).extend A g = 0 :=
  (silent C).relation A () (AddSubgroup.mem_top g)

/-- With the integer labels, even changing the state sets and comparison cannot
make all the action laws hold at an occupied fiber. -/
theorem impossible (D : Actions (label C)) : IsEmpty (D.X.obj A) := by
  constructor
  intro x
  exact (different A).2 (D.relation A x (((collapse C).project_zero A _).mp (different A).1))

/-- The orbit of zero in this example cannot reach the odd class by word images. -/
theorem missing : ¬Function.Surjective ((period C).extend A) := by
  intro h
  obtain ⟨g,hg⟩ := h ((label C).extend A (FreeAbelianGroup.of (1 : ℤ)))
  exact (different A).2 (hg.symm.trans (kills A g))

end Test

end SHIGURE.Saga
