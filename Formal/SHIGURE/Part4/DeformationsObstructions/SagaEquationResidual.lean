import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationRestriction

/-! # Actual residuals in the generated quotient of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Equations
variable (E : Equations.{u,v,w,t,r,s} C)

/-- Symbolic violations vanish in the quotient. -/
theorem symbolic_zero (A : Cᵒᵖ) (i : E.Required.obj A) (a : E.Atom.obj A) :
    Ideal.Quotient.mk (E.ideal A) (E.ν A i a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨i,a⟩,rfl⟩)

/-- Actual residuals need not vanish modulo the symbolic coordinates. -/
def residual (A : Cᵒᵖ) (x : E.Read.obj A) (i : E.Required.obj A) (a : E.Atom.obj A) :
    E.Ring A := Ideal.Quotient.mk (E.ideal A) (E.ε A x i a)

/-- Precisely those actual residuals lying in the generated ideal disappear. -/
theorem residual_zero (A : Cᵒᵖ) (x : E.Read.obj A) (i : E.Required.obj A)
    (a : E.Atom.obj A) : E.residual A x i a = 0 ↔ E.ε A x i a ∈ E.ideal A :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Actual residuals commute with restriction on all three inputs. -/
theorem cut_residual {A B : Cᵒᵖ} (f : A ⟶ B) (x : E.Read.obj A) (i : E.Required.obj A)
    (a : E.Atom.obj A) : E.cut f (E.residual A x i a) =
      E.residual B (E.Read.map f x) (E.Required.map f i) (E.Atom.map f a) := by
  unfold residual
  rw [cut_mk,E.actual]

end Equations

end SHIGURE.Saga
