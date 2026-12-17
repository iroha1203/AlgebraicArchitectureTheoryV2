import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelative

/-! # Relative face and three-cell values in Section 12.4

Closure of the fixed part keeps each application in both scripts.
Transport along any suffix preserves the zero value at the retained face.
-/

namespace SHIGURE.AffineReduction
open Ariadne Quiver
universe u v w t r s
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y : V}
variable (K : Cells.{w,t,r,s} V) (L : Layout K) {p q : Path x y}

/-- In Construction 11.2 the signed weight of a fixed step vanishes
in either orientation because its named face is fixed. -/
theorem weight_eq_zero_of_inside (a : P.C2 K) (h : a ∈ P.faces K L)
    (e : Step K.toFaces p q) (he : e.inside L.P.edges L.P.faces) :
    P.weight K e a = 0 := by
  change ∀ f ∈ L.P.faces, a f = 0 at h
  cases e with
  | positive f l r =>
    change P.carry r (a f) = 0
    rw [h f he.1, map_zero]
  | negative f l r =>
    change -(P.carry r (a f)) = 0
    rw [h f he.1, map_zero, neg_zero]

/-- The support condition of Construction 11.2 makes every summand
of a fixed script vanish on a relative face cochain. -/
theorem replay_eq_zero_of_during (a : P.C2 K) (h : a ∈ P.faces K L)
    (l : Script K.toFaces p q) (hl : During L.P.edges L.P.faces l) :
    P.replay K l a = 0 := by
  induction l with
  | nil => rfl
  | cons l e ih =>
    change P.weight K e a + P.replay K l a = 0
    rw [P.weight_eq_zero_of_inside K L a h e hl.2, ih hl.1, add_zero]

/-- For the complex of Section 12.4, closure of the fixed part gives
the two vanishing script sums needed to restrict the last differential. -/
theorem d2_mem (a : P.C2 K) (h : a ∈ P.faces K L) : P.d2 K a ∈ P.triples K L := by
  intro g hg
  obtain ⟨_, _, _, _, hu, hl⟩ := L.P.triple g hg
  change P.replay K (K.upper g) a - P.replay K (K.lower g) a = 0
  rw [P.replay_eq_zero_of_during K L a h _ hu, P.replay_eq_zero_of_during K L a h _ hl,
    sub_zero]

end Core
end SHIGURE.AffineReduction
