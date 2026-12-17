import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSelf
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGrading
import Mathlib.CategoryTheory.Endomorphism

/-! # Automorphisms of actual lifts in degree minus one (Section 12.4) -/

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
variable (g : S.Actual L E)

/-- Every closed coefficient recovers exactly the corresponding arrow. -/
def selfEquiv : S.Arrow L E g g ≃ (P.tensor (Kernel π)).stabilizer K L E where
  toFun := S.stabilizes L E g
  invFun := S.fixes L E g
  left_inv b := by
    apply Subtype.ext
    exact (P.gauges π).symm_apply_apply b.val
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact (P.gauges π).apply_symm_apply b.val.val

/-- Composition of automorphisms is carried to addition in the kernel. -/
def aut : Aut g ≃* Multiplicative ((P.tensor (Kernel π)).stabilizer K L E) where
  toEquiv := ((Groupoid.isoEquivHom g g).trans (S.selfEquiv L E g)).trans
    Multiplicative.ofAdd
  map_mul' f h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply Subtype.ext
    exact (P.gauges_comp π h.hom.val f.hom.val).trans (add_comm _ _)

/-- The actual automorphism group in the deformation grading. -/
def autMinusOne (e : (P.tensor (Kernel π)).Aligned K) :
    Aut g ≃* Multiplicative ((P.tensor (Kernel π)).deformation K L E e |>.homology (-1)) :=
  (S.aut L E g).trans ((P.tensor (Kernel π)).minusOne K L E e).symm.toMultiplicative

end Source
end Core

end SHIGURE.AffineReduction
