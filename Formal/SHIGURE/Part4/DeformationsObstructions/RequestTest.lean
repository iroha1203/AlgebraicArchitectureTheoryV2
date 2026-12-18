import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTaylor

/-! # A prescribed variable with no internal remedy in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder
namespace Test
variable (k : Type u) [CommRing k]

/-- The sole equation requires the prescribed variable to vanish. -/
def fixed (_ : Unit) : MvPolynomial (Unit ⊕ Unit) k := X (.inr ())

/-- The origin is a solution. -/
theorem at_zero : Solves (fixed k) 0 0 :=
  fun _ => aeval_X _ _

/-- The unit value of the prescribed coordinate violates the equation. -/
theorem fails [Nontrivial k] : ¬ Solves (fixed k) 1 0 := by
  intro h
  have e := h ()
  rw [fixed,aeval_X] at e
  exact one_ne_zero e

/-- With no variation of the prescribed variable the origin lifts. -/
theorem still : Nonempty (Solutions (fixed k) 0 0 0) :=
  ⟨0,fun _ => (aeval_X _ _).trans ((jet_zero 0 0).mpr ⟨rfl,rfl⟩)⟩

/-- No internal coefficient can repair the unit variation. -/
theorem blocked [Nontrivial k] : ¬ Nonempty (Solutions (fixed k) 0 0 1) := by
  rintro ⟨u,h⟩
  have e := h ()
  rw [fixed,aeval_X] at e
  exact one_ne_zero ((jet_zero 0 1).mp e).2

end Test

end SHIGURE.Request
