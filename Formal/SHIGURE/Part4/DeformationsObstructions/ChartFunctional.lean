import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData

/-! # Reading a conormal functional on actual equations

## Implementation notes

The relative presentation and its conormal module live over the fixed
coefficient ring. The cell complex uses the original base ring. We first
evaluate on the kernel of the presentation and include the target
cotangent module in the thick algebra using the square-zero hypothesis.
Restricting scalars afterwards preserves the actual values on equations.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Algebra SquareZero
namespace Relation
variable {S B R A : Type u} [CommRing S] [CommRing B] [CommRing R] [CommRing A]
  [Algebra S B] [Algebra S R] [Algebra S A] [Algebra A R] [IsScalarTower S A R]
  (P : Extension.{u} S A) (π : B →ₐ[S] R) (hp : Function.Surjective π)
  (h : RingHom.ker π ^ 2 = ⊥)


/-- The conormal module of the square-zero extension takes its
values in the actual kernel. -/
def output (h : RingHom.ker π ^ 2 = ⊥) : (Extension.ofSurjective π hp).Cotangent →ₗ[S] Kernel π where
  toFun z := ⟨includeCoeff (E := Extension.ofSurjective π hp) h z,reduce_coeff (E := Extension.ofSurjective π hp) h z⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := by
    apply Subtype.ext
    exact LinearMap.map_smul_of_tower (includeCoeff (E := Extension.ofSurjective π hp) h) a x

/-- Restrict the functional to the original coefficient ring by
precomposing with the conormal quotient. -/
def readFunctional (h : RingHom.ker π ^ 2 = ⊥)
    (g : P.Cotangent →ₗ[A] (Extension.ofSurjective π hp).Cotangent) : P.ker →ₗ[S] Kernel π :=
  (output π hp h).comp ((g.restrictScalars S).comp
    ((Extension.Cotangent.mk (P := P)).restrictScalars S))

end Relation

end SHIGURE.AffineReduction
