import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEndpoints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTelescope

/-! # The three relative differentials of Section 12.4 -/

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
variable (L : Layout K) (S : Set L.Candidate)

/-- The permitted relative vertex changes act on the permitted edges. -/
def r0 : P.vertices K L S →ₗ[k] P.allowed K L S :=
  (P.d0.comp (P.vertices K L S).subtype).codRestrict _ fun b => b.property.2

/-- Permitted changes of edge operations give relative discrepancies. -/
def r1 : P.allowed K L S →ₗ[k] P.faces K L :=
  ((P.d1 K).comp (P.allowed K L S).subtype).codRestrict _
    fun h => P.d1_mem K L S h.val h.property

/-- The final differential compares the two scripts on each three-cell. -/
def r2 : P.faces K L →ₗ[k] P.triples K L :=
  ((P.d2 K).comp (P.faces K L).subtype).codRestrict _
    fun c => P.d2_mem K L c.val c.property

/-- The vertex differential acts by the original endpoint formula. -/
theorem r0_val (b : P.vertices K L S) :
    (P.r0 K L S b).val = P.d0 b.val := rfl

/-- The relative equation uses the original signed difference of path sums. -/
theorem r1_val (a : P.allowed K L S) :
    (P.r1 K L S a).val = P.d1 K a.val := rfl

/-- The three-cell condition uses the same signs after restriction. -/
theorem r2_val (c : P.faces K L) :
    (P.r2 K L c).val = P.d2 K c.val := rfl

/-- A vertex identification does not change any relative discrepancy. -/
theorem r1_r0 (e : P.Aligned K) (b : P.vertices K L S) :
    P.r1 K L S (P.r0 K L S b) = 0 :=
  Subtype.ext (P.d1_d0 K e b.val)

/-- Every allowed change in the discrepancy is relatively closed. -/
theorem r2_r1 (e : P.Aligned K) (a : P.allowed K L S) :
    P.r2 K L (P.r1 K L S a) = 0 :=
  Subtype.ext (P.d2_d1 K e a.val)

end Core

end SHIGURE.AffineReduction
