import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFunctional
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareClass

/-! # Additivity and evaluation of conormal functionals -/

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


/-- Vary the functional additively while keeping the square-zero kernel fixed. -/
def functional (h : RingHom.ker π ^ 2 = ⊥) :
    (P.Cotangent →ₗ[A] (Extension.ofSurjective π hp).Cotangent) →+
      P.ker →ₗ[S] Kernel π where
  toFun := readFunctional P π hp h
  map_zero' := by
    ext z
    exact congrArg Subtype.val (map_zero (output π hp h))
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact map_add (output π hp h) (x (Extension.Cotangent.mk z)) (y (Extension.Cotangent.mk z))

/-- For a lift of the presentation, the functional on a relation
is the value of that very relation under the lift. -/
theorem read_residual (F : P.Hom (Extension.ofSurjective π hp)) (z : P.ker) :
    (functional P π hp h (Extension.Cotangent.map F) z).val = F.toAlgHom z.val :=
  residual_mk (E := Extension.ofSurjective π hp) h F z

end Relation

end SHIGURE.AffineReduction
