import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairPoint

/-! # The three independent corrections in Theorem 12.16(2)

## Implementation notes

The equations retain the individual second-order coefficients. Using
only three vanishing conditions would forget the lower point needed
to compare the residuals for two choices.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- A second-order point in coordinates, retaining the three actual
pair corrections and their equations in the conormal dual. -/
structure Corrections where
  /-- Correction with indices 12. -/
  x : Ambient ι k
  /-- Correction with indices 13. -/
  y : Ambient ι k
  /-- Correction with indices 23. -/
  z : Ambient ι k
  /-- The first and second directions lift together. -/
  xy : jacobian S x + binary S u v = 0
  /-- The first and third directions lift together. -/
  xz : jacobian S y + binary S u w = 0
  /-- The second and third directions lift together. -/
  yz : jacobian S z + binary S v w = 0

/-- Under precisely the three pair conditions one may choose simultaneous
corrections, without imposing any further compatibility. -/
theorem corrections_iff :
    Nonempty (Corrections S u v w) ↔
      mixed S u v = 0 ∧ mixed S u w = 0 ∧ mixed S v w = 0 := by
  rw [mixed_zero,mixed_zero,mixed_zero]
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨c.x,c.xy⟩,⟨c.y,c.xz⟩,⟨c.z,c.yz⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨⟨x,y,z,hx,hy,hz⟩⟩

end SHIGURE.Mixed
