import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingCut
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationResidual

/-! # The actual period relation and integer readings in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable (m : ℕ) (U : I → Set (V ⊕ E))

/-- A single required equation and support, with symbolic period and
actual integer residual independent of the semantic construction. -/
def equations : Saga.Equations (Region U) where
  O := observations U
  Required := (Functor.const _).obj Unit
  Atom := (Functor.const _).obj Unit
  Read := observations U ⋙ forget CommRingCat
  ν X _ _ := write X.unop.val (m : ℤ)
  ε _ n _ _ := n
  symbolic _ _ _ := rfl
  actual _ _ _ _ := rfl

/-- The symbolic coordinate alone generates the ideal of multiples of m. -/
theorem period (X : (Region U)ᵒᵖ) :
    (equations m U).ideal X = Ideal.span ({write X.unop.val (m : ℤ)} :
      Set (scalars ℤ X.unop.val)) := by
  change Ideal.span (Set.range fun _ : Unit × Unit => write X.unop.val (m : ℤ)) = _
  rw [Set.range_const]

end Graph
end SHIGURE.Rotation
