import Formal.SHIGURE.Part4.DeformationsObstructions.BandAssoc

/-! # Closedness of the triple discrepancy in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded.Transitions
open Cech
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}
variable (g : Transitions D) (L : Band D M)

/-- Each face component of the discrepancy is the defect of the restricted
arrows on the quadruple intersection. -/
theorem on_quadruple (s : Simplex I 3) (q : Fin 4) :
    component M s q (g.discrepancy L) =
      g.defect L ((face_le U s q).trans (overlap_le U (face s q) 0))
        ((face_le U s q).trans (overlap_le U (face s q) 1))
        ((face_le U s q).trans (overlap_le U (face s q) 2))
        ((face s q).strictMono (by decide)) ((face s q).strictMono (by decide)) :=
  g.cut_defect L (face_le U s q) (overlap_le U (face s q) 0)
    (overlap_le U (face s q) 1) (overlap_le U (face s q) 2)
    ((face s q).strictMono (by decide)) ((face s q).strictMono (by decide))

/-- The triple composite of aligned transitions is a Čech two-cocycle. -/
theorem cocycle (hg : Aligned L g) : delta M 2 (g.discrepancy L) = 0 := by
  funext s
  change delta M 2 (g.discrepancy L) s = 0
  rw [delta_two, sub_add_eq_add_sub, sub_eq_zero, sub_eq_iff_eq_add',
    g.on_quadruple L s 0, g.on_quadruple L s 1, g.on_quadruple L s 2, g.on_quadruple L s 3]
  exact g.quadruple L hg (overlap_le U s 0) (overlap_le U s 1)
    (overlap_le U s 2) (overlap_le U s 3) (s.strictMono (by decide))
    (s.strictMono (by decide)) (s.strictMono (by decide))

end SHIGURE.Banded.Transitions
