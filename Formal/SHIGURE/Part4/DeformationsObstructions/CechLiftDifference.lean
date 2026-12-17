import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftRestrict
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # The specified difference on ordered pairs in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- Restrict a choice at one end of an ordered pair to its intersection. -/
def endValue (p : L.Choices) (s : Simplex I 1) (i : Fin 2) : L.fiber (overlap U s) :=
  L.restrict (face_le U s i) (p (face s i))

/-- The later lift minus the earlier one on each pair. -/
def difference (p : L.Choices) : Cochains M 1 :=
  letI := L.torsor
  fun s => L.endValue p s 0 -ᵥ L.endValue p s 1

/-- Evaluate the difference on one ordered pair of members. -/
theorem difference_apply (p : L.Choices) (s : Simplex I 1) :
    letI := L.torsor
    L.difference p s = L.endValue p s 0 -ᵥ L.endValue p s 1 := rfl

/-- The local translation taking the earlier lift to the later one is unique. -/
theorem unique (p : L.Choices) (s : Simplex I 1) (a : sections M (overlap U s)) :
    letI := L.torsor
    L.endValue p s 0 = a +ᵥ L.endValue p s 1 ↔ L.difference p s = a := by
  letI := L.torsor
  exact eq_vadd_iff_vsub_eq _ _ _

/-- Read the same endpoint after two restrictions in either order. -/
theorem endpoint (p : L.Choices) (s : Simplex I 2) (i : Fin 3) (j : Fin 2) :
    L.restrict (face_le U s (i.succAbove j))
      (L.endValue p (face s (i.succAbove j)) (j.predAbove i)) =
    L.restrict (face_le U s i) (L.endValue p (face s i) j) := by
  unfold endValue
  rw [restrict_restrict,restrict_restrict]
  have e {a b : Simplex I 0} (h : overlap U s ≤ overlap U a)
      (k : overlap U s ≤ overlap U b) (eq : a = b) :
      L.restrict h (p a) = L.restrict k (p b) := by subst b; rfl
  exact e _ _ (face_face s i j)

end Lifts

end SHIGURE.Cech
