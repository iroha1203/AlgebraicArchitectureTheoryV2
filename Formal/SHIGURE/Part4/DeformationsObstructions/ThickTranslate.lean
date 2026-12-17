import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGroupoid
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSquare

/-! # Comparisons between arbitrary actual endpoints (Section 12.4) -/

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

/-- The extracted edge cochain of any actual object, without choosing
a presentation of this object as a realization of a solution. -/
def coord (g : S.Actual L E) : (P.tensor (Kernel π)).allowed K L E :=
  ⟨S.lifts.symm g.val,(S.keeps_iff L E _).mp (by
    rw [Equiv.apply_symm_apply]; exact g.property.1)⟩

/-- The extracted cochain recovers the actual family. -/
theorem coord_apply (g : S.Actual L E) :
    S.changeBy (S.coord L E g).val = S.forget g.val :=
  S.recover g.val

variable (g h : S.Actual L E)

/-- Intertwining two actual objects amounts to changing their extracted
cochains by the differential of the vertex label. -/
theorem translate_iff (b : P.Gauge π) :
    P.Intertwines π (S.forget g.val) (S.forget h.val) b ↔
      (S.coord L E h).val = (S.coord L E g).val + (P.tensor (Kernel π)).d0 (P.gauges π b) := by
  rw [← S.coord_apply L E g,← S.coord_apply L E h,S.intertwines_iff]

end Source
end Core

end SHIGURE.AffineReduction
