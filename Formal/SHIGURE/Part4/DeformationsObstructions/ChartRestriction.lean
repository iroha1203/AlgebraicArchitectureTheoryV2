import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMember

/-! # Conormal evaluation on the original polynomial ideal -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Algebra SquareZero
open scoped Ideal.Quotient
namespace Relation
variable {S B R ι : Type u} [CommRing S] [CommRing B] [CommRing R]
  [Algebra S B] [Algebra S R] (I : Ideal (MvPolynomial ι S))
variable (k : Type u) [CommRing k] [Algebra k S] [Algebra k B] [Algebra k R]
  [IsScalarTower k S B] [IsScalarTower k S R] (π : B →ₐ[S] R)
  (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥)
  [Algebra (MvPolynomial ι S ⧸ I) R] [IsScalarTower S (MvPolynomial ι S ⧸ I) R]


/-- Evaluate a functional on polynomial relations, with values in the
actual kernel over the original coefficient ring. -/
def restrict (h : RingHom.ker π ^ 2 = ⊥) :
    ((quotientGenerators I).toExtension.Cotangent →ₗ[MvPolynomial ι S ⧸ I]
      (Extension.ofSurjective π hp).Cotangent) →+ I →ₗ[k] Kernel (π.restrictScalars k) :=
  (narrow I k π).comp (functional (quotientGenerators I).toExtension π hp h)

/-- A representative of the specified obstruction evaluates to the
actual value of each equation in the thicker algebra. -/
theorem restrict_map
    (F : (quotientGenerators I).toExtension.Hom (Extension.ofSurjective π hp)) (z : I) :
    (restrict I k π hp h (Extension.Cotangent.map F) z).val = F.toAlgHom z.val :=
  read_residual _ π hp h F (member I z)

end Relation

end SHIGURE.AffineReduction
