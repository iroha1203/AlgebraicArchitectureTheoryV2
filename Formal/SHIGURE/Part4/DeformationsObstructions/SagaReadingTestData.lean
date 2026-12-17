import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingWords

/-! # A constant integer observation model on any intersection diagram -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Test
variable (C : Type u) [Category.{v} C]

/-- Collapse all words. Even this extreme case allows a reading on generators. -/
def collapse : Presentation.{u,v,0} C where
  S := (Functor.const Cᵒᵖ).obj ℤ
  rel _ := ⊤
  stable _ := by simp

/-- One required coordinate of period two. -/
def parity : Equations.{u,v,0,0,0,0} C where
  O := (Functor.const Cᵒᵖ).obj (CommRingCat.of ℤ)
  Required := (Functor.const Cᵒᵖ).obj Unit
  Atom := (Functor.const Cᵒᵖ).obj Unit
  Read := (Functor.const Cᵒᵖ).obj ℤ
  ν _ _ _ := (2 : ℤ)
  ε _ n _ _ := n
  symbolic _ _ _ := rfl
  actual _ _ _ _ := rfl

/-- Read the integer label itself. -/
def label : Reading (collapse C) (parity C) where
  support _ _ := ()
  index _ _ := ()
  read _ n := n
  support_map _ _ := rfl
  index_map _ _ := rfl
  read_map _ _ := rfl

/-- The symbolic coordinate generates exactly the even integers. -/
theorem ideal (A : Cᵒᵖ) : (parity C).ideal A = Ideal.span ({2} : Set ℤ) := by
  change Ideal.span (Set.range fun _ : Unit × Unit => (2 : ℤ)) = _
  rw [Set.range_const]

end Test

end SHIGURE.Saga
