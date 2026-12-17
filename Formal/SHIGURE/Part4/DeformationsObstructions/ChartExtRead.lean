import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-! # Reading the specified Ext class in a polynomial presentation -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Algebra SquareZero
namespace Relation
variable {S T D ι : Type u} [CommRing S] [CommRing T] [CommRing D]
  [Algebra S T] [Algebra S D] (A : CommAlgCat.{u} S) (y : A →ₐ[S] D)
  (f : T →ₐ[S] D) (hp : Function.Surjective f)


/-- Applying the inverse of the presentation isomorphism reads the
specified Ext class on any ambient lift. -/
theorem read_specified (G : Generators S A ι) :
    letI := y.toAlgebra
    ∀ F : G.toExtension.Hom (Extension.ofSurjective f hp),
    Cotangent.extOne A (Cotangent.coefficients A y f hp) G
      (Cotangent.specifiedExt A y f hp) =
    Conormal.obstruction G.toExtension (Extension.ofSurjective f hp).Cotangent
      (Extension.Cotangent.map F) := by
  letI := y.toAlgebra
  intro F
  rw [Cotangent.specifiedExt_eq A y f hp G,Cotangent.extOne,AddEquiv.symm_apply_apply]
  exact atPoint_eq G y f hp F

end Relation

end SHIGURE.AffineReduction
