import Formal.SHIGURE.Part4.DeformationsObstructions.BandAdjust
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTriple

/-! # Reading a pair correction on the faces of a triple -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- Evaluating at the pair reconstructed from its two entries reads
the original cochain value on any smaller intersection. -/
theorem restrict_pair (a : Cochains M 1) (s : Simplex I 1) {A : Region U}
    (h : A ≤ overlap U s) (e : s 0 < s 1) :
    res M (pair_le (h.trans (overlap_le U s 0)) (h.trans (overlap_le U s 1)) e)
      (a (pair e)) = res M h (a s) := by
  have eq : pair e = s := by
    ext k
    rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) k with rfl | rfl <;> rfl
  have changePair {r t : Simplex I 1} (x : A ≤ overlap U r) (y : A ≤ overlap U t)
      (p : r = t) : res M x (a r) = res M y (a t) := by
    subst t
    rfl
  exact changePair _ _ eq

/-- The increment to any predicted transition is the matching face component. -/
theorem correction_face (a : Cochains M 1) (s : Simplex I 2) (q : Fin 3) :
    let t := face s q
    let h := face_le U s q
    res M (pair_le (h.trans (overlap_le U t 0)) (h.trans (overlap_le U t 1))
      (t.strictMono (by decide))) (a (pair (t.strictMono (show (0 : Fin 2) < 1 by decide)))) =
      component M s q a :=
  restrict_pair a _ _ _

end Transitions

end SHIGURE.Banded
