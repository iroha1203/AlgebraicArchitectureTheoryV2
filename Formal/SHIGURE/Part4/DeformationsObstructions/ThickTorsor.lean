import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapOnto
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapAction
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGrading

/-! # The isomorphism classes carry the action of degree zero (Section 12.4) -/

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

/-- The action of the relative first cohomology on actual isomorphism classes. -/
def torsor (hne : Nonempty (S.Actual L E)) :
    AddTorsor ((P.tensor (Kernel π)).changes K L E (P.aligned_kernel π K e))
      (Difference.Components (S.Actual L E)) :=
  Difference.torsor (S.gap L E e) (S.gap_add L E e) (S.gap_zero L E e)
    (S.gap_onto L E e) hne

/-- Label the same difference in degree zero of the deformation complex. -/
def gapD :
    ((P.tensor (Kernel π)).deformation K L E (P.aligned_kernel π K e)).homology 0 :=
  ((P.tensor (Kernel π)).degreeZero K L E (P.aligned_kernel π K e)).symm (S.gap L E e g h)

/-- The degree-zero deformation cohomology acts freely and transitively on
the set of actual lifts modulo reidentification, when that set is nonempty. -/
def deformationTorsor (hne : Nonempty (S.Actual L E)) :
    AddTorsor (((P.tensor (Kernel π)).deformation K L E (P.aligned_kernel π K e)).homology 0)
      (Difference.Components (S.Actual L E)) := by
  let d := ((P.tensor (Kernel π)).degreeZero K L E (P.aligned_kernel π K e)).symm
  exact Difference.torsor (S.gapD L E e)
    (fun x y z => (map_add d _ _).symm.trans (congrArg d (S.gap_add L E e x y z)))
    (fun x y => (d.map_eq_zero_iff).trans (S.gap_zero L E e x y))
    (fun y => d.surjective.comp (S.gap_onto L E e y)) hne

/-- Subtracting two isomorphism classes recovers the class of their actual difference. -/
theorem deformation_sub (hne : Nonempty (S.Actual L E)) :
    (S.deformationTorsor L E e hne).vsub (Difference.component g) (Difference.component h) =
      S.gapD L E e g h := rfl

end Source
end Core

end SHIGURE.AffineReduction
