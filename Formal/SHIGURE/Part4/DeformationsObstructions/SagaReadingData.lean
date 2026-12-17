import Formal.SHIGURE.Part4.DeformationsObstructions.SagaWordQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationResidual

/-! # Reading supported atoms as residuals in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

/-- All three assignments commute with restriction. Neither the kernel nor
surjectivity of their extension is part of the data. -/
structure Reading (P : Presentation.{u,v,w} C) (E : Equations.{u,v,w,t,r,s} C) where
  /-- Support of the operation. -/
  support : ∀ A, P.S.obj A → E.Atom.obj A
  /-- Associated required equation. -/
  index : ∀ A, P.S.obj A → E.Required.obj A
  /-- Realization reading used to evaluate its residual. -/
  read : ∀ A, P.S.obj A → E.Read.obj A
  /-- Naturality of the support. -/
  support_map : ∀ {A B} (f : A ⟶ B) a, E.Atom.map f (support A a) = support B (P.S.map f a)
  /-- Naturality of the equation assignment. -/
  index_map : ∀ {A B} (f : A ⟶ B) a, E.Required.map f (index A a) = index B (P.S.map f a)
  /-- Naturality of the reading. -/
  read_map : ∀ {A B} (f : A ⟶ B) a, E.Read.map f (read A a) = read B (P.S.map f a)

namespace Reading
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
variable (L : Reading P E)

/-- Image of a supported atom in the generated equation quotient. -/
def chi (A : Cᵒᵖ) (a : P.S.obj A) : E.Ring A :=
  E.residual A (L.read A a) (L.index A a) (L.support A a)

/-- Restricting an atom commutes with reading its image. -/
theorem chi_map {A B : Cᵒᵖ} (f : A ⟶ B) (a : P.S.obj A) :
    E.cut f (L.chi A a) = L.chi B (P.S.map f a) := by
  unfold chi
  rw [Equations.cut_residual,L.read_map,L.index_map,L.support_map]

end Reading

end SHIGURE.Saga
