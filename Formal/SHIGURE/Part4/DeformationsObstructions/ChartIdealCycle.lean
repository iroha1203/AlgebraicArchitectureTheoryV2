import Formal.SHIGURE.Part4.DeformationsObstructions.ChartEvaluate
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeMaps

/-! # The additive comparison to relative two-cocycles -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]
variable (v : c.Valid)
universe z
variable {N : Type z} [AddCommGroup N] [Module k N] (f : c.relations →ₗ[k] N)

/-- All functionals on the ideal land in the kernel of the actual
relative differential, additively in the functional. -/
def toCycles :
    (c.relations →ₗ[k] N) →+ ((P.tensor N).r2 K L).toAddMonoidHom.ker where
  toFun f := ⟨⟨c.evaluate v f,c.evaluate_fixed v f⟩,Subtype.ext (c.evaluate_closed v f)⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (0 : c.relations →ₗ[k] N).lTensor (P.A (K.tgt i)) (c.idealFaces v i) = 0
    rw [LinearMap.lTensor_zero,LinearMap.zero_apply]
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (f + g).lTensor (P.A (K.tgt i)) (c.idealFaces v i) = _
    rw [LinearMap.lTensor_add]
    rfl

/-- On each face this comparison reads the corresponding entry of the
universal relation with the given coefficients. -/
theorem toCycles_apply (i : K.F) :
    (c.toCycles v f).val.val i = f.lTensor (P.A (K.tgt i)) (c.idealFaces v i) := rfl

end Constants
end Core

end SHIGURE.AffineReduction
