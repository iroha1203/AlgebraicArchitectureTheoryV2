import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRead

/-! # Reading polynomial equations in the presentation kernel -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Algebra SquareZero
open scoped Ideal.Quotient
namespace Relation
variable {S B R ι : Type u} [CommRing S] [CommRing B] [CommRing R]
  [Algebra S B] [Algebra S R] (I : Ideal (MvPolynomial ι S))


/-- A relation viewed in the kernel of the standard presentation.
The underlying polynomial is unchanged. -/
def member : I →ₗ[S] (quotientGenerators I).toExtension.ker where
  toFun z := ⟨z.val, show z.val ∈ (quotientGenerators I).toExtension.ker from by
    rw [quotientGenerators_ker]
    exact z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k : Type u) [CommRing k] [Algebra k S] [Algebra k B] [Algebra k R]
  [IsScalarTower k S B] [IsScalarTower k S R] (π : B →ₐ[S] R)

/-- Restrict scalars on both the relations and the square-zero kernel. -/
def narrow : ((quotientGenerators I).toExtension.ker →ₗ[S] Kernel π) →+
    I →ₗ[k] Kernel (π.restrictScalars k) where
  toFun g := (g.comp (member I)).restrictScalars k
  map_zero' := rfl
  map_add' _ _ := rfl

end Relation

end SHIGURE.AffineReduction
