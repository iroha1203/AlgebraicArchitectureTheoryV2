import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEdges
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGauge
import Mathlib.Tactic.Abel

/-! # The actual square of affine operations and the vertex differential (Section 12.4) -/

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

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable [∀ x, Module.Free k (P.A x)]

/-- Reading a single square gives the signed endpoint difference, even
when evaluated on an arbitrary input. -/
theorem square_iff (h g : (P.tensor (Kernel π)).Values) (b : P.Gauge π)
    (e : Edge V) (x : B ⊗[k] P.A e.1) :
    (b e.2.1).val ((S.changeBy h e).val x) =
      (S.changeBy g e).val ((b e.1).val x) ↔
    g e = (h + (P.tensor (Kernel π)).d0 (P.gauges π b)) e := by
  rw [P.gauge_apply π b, P.gauge_apply π b, S.change_apply, S.change_apply,
    apply_eq (P.ρ e) B _ (_ + x),map_add, ← insert_core,
    add_assoc, ← apply_eq (P.ρ e) B (S.family e) x,
    ← add_assoc, ← add_assoc, add_left_inj, ← map_add, ← map_add,
    (faithful π (P.A e.2.1)).eq_iff]
  change _ ↔ g e = h e + (P.gauges π b e.2.1 -
    (P.ρ e).rTensor (Kernel π) (P.gauges π b e.1))
  rw [add_comm (P.gauges π b e.2.1),← add_sub_assoc,eq_sub_iff_add_eq,eq_comm]

/-- Requiring commutation over all edges and inputs is exactly translation
by the coefficient coboundary of the extracted vertex family. -/
theorem intertwines_iff (h g : (P.tensor (Kernel π)).Values) (b : P.Gauge π) :
    P.Intertwines π (S.changeBy h) (S.changeBy g) b ↔
      g = h + (P.tensor (Kernel π)).d0 (P.gauges π b) := by
  constructor
  · exact fun a => funext fun e => (S.square_iff h g b e 0).mp (a e 0)
  · exact fun a e x => (S.square_iff h g b e x).mpr (congrFun a e)

end Source
end Core

end SHIGURE.AffineReduction
