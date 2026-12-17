import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTranslate
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEquation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAlignment

/-! # Differences of actual affine operations and their classes (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

open CategoryTheory
namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (e : (P.extend B).Aligned K) (g h l : S.Actual L E)

include e in
/-- Both objects solve the same affine face equation, so their difference is closed. -/
theorem difference_closed :
    (P.tensor (Kernel π)).r1 K L E (S.coord L E g - S.coord L E h) = 0 := by
  have p (f : S.Actual L E) :
      (P.tensor (Kernel π)).d1 K (S.coord L E f).val = -S.defect :=
    (S.repair_iff e _).mp (by rw [S.coord_apply]; exact f.property.2)
  rw [map_sub,sub_eq_zero]
  exact Subtype.ext ((p g).trans (p h).symm)

/-- The actual difference in the kernel of the relative differential. -/
def difference : ((P.tensor (Kernel π)).r1 K L E).toAddMonoidHom.ker :=
  ⟨S.coord L E g - S.coord L E h,S.difference_closed L E e g h⟩

/-- The class measuring whether a vertex reidentification exists. -/
def gap : (P.tensor (Kernel π)).changes K L E (P.aligned_kernel π K e) :=
  Cohomology.cls ((P.tensor (Kernel π)).r0 K L E).toAddMonoidHom
    ((P.tensor (Kernel π)).r1 K L E).toAddMonoidHom
    ((P.tensor (Kernel π)).r1_r0 K L E (P.aligned_kernel π K e)) (S.difference L E e g h)

/-- Addition of classes follows the order of the difference. -/
theorem gap_add : S.gap L E e g h + S.gap L E e h l = S.gap L E e g l := by
  rw [gap,gap,gap,← map_add]
  exact congrArg _ (Subtype.ext (sub_add_sub_cancel (S.coord L E g)
    (S.coord L E h) (S.coord L E l)))

end Source
end Core

end SHIGURE.AffineReduction
