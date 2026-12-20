import Formal.SHIGURE.Part6.OverwritePareto.Network.Replacement
import Formal.SHIGURE.Part6.RepairObservation.Network.Translation
import Mathlib.LinearAlgebra.Pi

/-! # Constructing each face coefficient from its path products

## Implementation notes

Evaluate the linear path correction on a single edge to obtain the
corresponding block of (21.19). Its list formula retains all repetitions,
with signs determined by the two sides of the face. A finite sum over
edge names then reconstructs the action on an arbitrary translation array.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
variable {x y : V}

/-- The empty product for the last occurrence of an edge is the identity.
In general all later matrices act on its translation, in travel order. -/
theorem path_after_sum (a : ↥K → A) (v : P) (w : Path x y) :
    translation D.M w (D.shiftsAfter K a v) =
      ((occurrences w).map fun i => linearPart D.M i.2 (D.shiftsAfter K a v i.1)).sum :=
  translation_sum D.M w (D.shiftsAfter K a v)

/-- The coefficient of a named edge in a path, adding an occurrence for
each position bearing the given name. -/
def pathBlock (w : Path x y) (e : Edge V) : A →ₗ[R] A :=
  (translation D.M w).comp (LinearMap.single R (fun _ => A) e)

/-- All suffix products contributing to one path coefficient, including
the case of no occurrence and the empty path. -/
theorem pathBlock_apply (w : Path x y) (e : Edge V) (a : A) :
    D.pathBlock w e a =
      ((occurrences w).map fun i => if i.1 = e then linearPart D.M i.2 a else 0).sum := by
  change translation D.M w (Pi.single e a) = _
  rw [translation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i.1 = e
  · rw [if_pos h]
    exact congrArg (linearPart D.M i.2) (by rw [h, Pi.single_eq_same])
  · rw [if_neg h, Pi.single_eq_of_ne h, map_zero]

/-- The face block of Construction 21.27 has positive contributions from
the left path and negative contributions from the right path. -/
def H (f : W.F) (e : Edge V) : A →ₗ[R] A :=
  D.pathBlock (W.left f) e - D.pathBlock (W.right f) e

/-- A block of (21.19) is precisely the correction on one named edge. -/
theorem H_apply (f : W.F) (e : Edge V) (a : A) :
    D.H f e a = faceMap D.M W (Pi.single e a) f := rfl

/-- Reconstruction of each face value from its family of edge blocks. -/
theorem faceMap_sum [Fintype (Edge V)] (t : Edge V → A) (f : W.F) :
    faceMap D.M W t f = ∑ e, D.H f e (t e) := by
  have decomp : (∑ e, Pi.single e (t e)) = t := Finset.univ_sum_single _
  conv_lhs => rw [← decomp, map_sum, Finset.sum_apply]
  rfl

end SHIGURE.Ariadne.Network.Primitives
