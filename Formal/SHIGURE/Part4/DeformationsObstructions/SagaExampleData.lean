import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTests
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffTest

/-! # Translations with a nonzero correction on a repeated cover -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace IntegerTest
open Cech Cech.Test

/-- Work on the actual nonempty intersection diagram of two equal members. -/
abbrev Diagram := Region repeatedCover

/-- The integer displacement of a composite operation. -/
def total : FreeAbelianGroup ℤ →+ ℤ := FreeAbelianGroup.lift id

/-- Actual integer translations are identified exactly by total displacement. -/
def translations : Presentation.{0,0,0} Diagram where
  S := (Functor.const _).obj ℤ
  rel _ := total.ker
  stable f := by
    change total.ker ≤ total.ker.comap (FreeAbelianGroup.map id)
    rw [FreeAbelianGroup.map_id]
    exact le_rfl

/-- A required zero coordinate leaves the observation ring unchanged. -/
def observations : Equations.{0,0,0,0,0,0} Diagram where
  O := (Functor.const _).obj (CommRingCat.of ℤ)
  Required := (Functor.const _).obj Unit
  Atom := (Functor.const _).obj Unit
  Read := (Functor.const _).obj ℤ
  ν _ _ _ := (0 : ℤ)
  ε _ n _ _ := n
  symbolic _ _ _ := rfl
  actual _ _ _ _ := rfl

/-- A translation is read at its integer label. -/
def reading : Reading translations observations where
  support _ _ := ()
  index _ _ := ()
  read _ n := n
  support_map _ _ := rfl
  index_map _ _ := rfl
  read_map _ _ := rfl

/-- The observation ideal vanishes by direct calculation on the required coordinate. -/
theorem ideal (A : Diagramᵒᵖ) : observations.ideal A = ⊥ := by
  change Ideal.span (Set.range fun _ : Unit × Unit => (0 : ℤ)) = ⊥
  rw [Set.range_const, Ideal.span_singleton_eq_bot.mpr rfl]

end IntegerTest

end SHIGURE.Saga
