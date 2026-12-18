import Formal.SHIGURE.Part4.DeformationsObstructions.MultiChange
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiScalar
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCokernel
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-! # A lower-order point based at the given scalar point in Theorem 12.16

## Implementation notes

The point of the lower quotient is intrinsic to A. Recording it
separately from any coordinates lets us compare two presentations of
one lifting problem. A choice of an ambient lift as part of Based
would also choose coordinates and would obscure this comparison.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra SquareZero
variable {k A B ι : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A k] [IsScalarTower k A k] [Algebra k B]
  {L : TopLine k B}

/-- A point of the lower quotient with the correct constant term.
This definition involves no polynomial presentation of A. -/
structure Based (L : TopLine k B) (A : Type u) [CommRing A] [Algebra k A] [Algebra A k] where
  /-- The point retaining the prescribed terms. -/
  point : A →ₐ[k] L.Lower
  /-- The constant term is the original point. -/
  origin : ∀ a, L.base (point a) = algebraMap A k a

namespace Based
variable (y : Based L A) (S : Generators k A ι)

/-- The actual coefficient identification of Theorem 12.2, with the
A-action given by this lower-order point. -/
def scalar :
    letI := y.point.toAlgebra
    k ≃ₗ[A] L.extension.Cotangent := by
  letI := y.point.toAlgebra
  exact L.scalar (A := A) y.origin

/-- Move the obstruction class at the given point to the obstruction
space O using the scalar coefficient in the highest monomial. -/
def specified (y : Based L A) : Obstruction S := by
  letI := y.point.toAlgebra
  exact (comparison S).symm
    (transport S.toExtension y.scalar.symm (atPoint S y.point L.project L.onto))

omit [IsScalarTower k A k] in
/-- The specified class is computed by the same coefficient change
on every presentation. -/
theorem specified_eq :
    letI := y.point.toAlgebra
    y.specified S = (comparison S).symm
      (transport S.toExtension y.scalar.symm (atPoint S y.point L.project L.onto)) := by
  rfl

end Based

end SHIGURE.Mixed
