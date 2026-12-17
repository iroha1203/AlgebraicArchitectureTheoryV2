import Formal.SHIGURE.Part4.DeformationsObstructions.BandTriple

/-! # Ordered triple compatibility without choosing an identification -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- The usual equality of the two transitions on each full ordered triple. -/
def Coherent : Prop :=
  ∀ s : Simplex I 2,
    g.link (overlap_le U s 1) (overlap_le U s 2) (s.strictMono (by decide)) ≫
      g.link (overlap_le U s 0) (overlap_le U s 1) (s.strictMono (by decide)) =
      g.link (overlap_le U s 0) (overlap_le U s 2) (s.strictMono (by decide))

/-- The zero cochain condition is the literal equality of the two composites. -/
theorem discrepancy_zero : g.discrepancy L = 0 ↔ g.Coherent := by
  constructor
  · intro h s
    exact (L.ratio_zero _ _).mp (congrFun h s)
  · intro h
    exact funext fun s => (L.ratio_zero _ _).mpr (h s)

end Transitions

end SHIGURE.Banded
