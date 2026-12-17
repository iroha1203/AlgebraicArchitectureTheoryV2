import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstants
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCoherence

/-! # The specified coefficients of the relative affine chart in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V)
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K)

/-- Read the Section 12.4 coefficients over the extension ring. Only fixed edges
contribute translations, while every face has a prescribed comparison. -/
def constants : P.Constants K L B where
  edge i := P.values B S.family i.val
  face := c

/-- For the base ring of Section 12.4, the fixed path laws at zero give the
translation equations. Linear alignment and coherence of the actual comparisons
supply the remaining relations of `Constants.Valid`. -/
theorem constants_valid (a : S.Respects L) (e : (P.extend B).Aligned K)
    (hc : P.Coherent K B S.family c) : (S.constants L).Valid where
  aligned := e
  law i hi := by
    rw [(S.constants L).defect_eq (P.values B S.family) (fun _ => rfl) i hi]
    change (c + (P.extend B).d1 K (P.values B S.family)) i = 0
    rw [← P.residual_eq K B c S.family]
    exact sub_eq_zero.mpr (a i hi 0)
  coherent := (P.coherent_iff K B S.family c).mp hc

end Source
end Core

end SHIGURE.AffineReduction
