import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRestrictions
import Mathlib.Data.ZMod.Basic

/-! # A restriction test invisible over reduced rings

## Implementation notes

Two single-variable charts have the same solutions over every reduced
ring. An identity substitution works from the origin to its thickening,
but not in the other direction. The actual value two in the ring of
integers modulo four detects the failure to preserve the relation.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.Thickening

open MvPolynomial

/-- Both charts have one coordinate and one relation. -/
def label : Names Unit := ⟨Unit, fun _ => Unit, fun _ => (), Unit⟩

/-- Use the equation X² = 0 at false and X = 0 at true. Both
candidate transition polynomials send the coordinate to itself. -/
def candidate : Raw (fun _ _ : Bool => Unit) (fun _ => label) ℤ :=
  ⟨fun i _ => if i then X () else X () ^ 2, fun _ => X⟩

/-- No reduced coefficient test sees a failure to carry the first
chart to the second one. -/
theorem reduced_test {S : Type u} [CommRing S] [IsReduced S]
    (z : Chart.Point (candidate.relation false) S) :
    eval₂Hom z.val.1 (fun a => eval₂Hom z.val.1 z.val.2
      (candidate.image (i := false) (j := true) () a)) (candidate.relation true ()) = 0 := by
  have hz : eval₂Hom z.val.1 z.val.2 (X () ^ 2) = 0 := z.property ()
  rw [map_pow] at hz
  change eval₂Hom z.val.1 (fun a => eval₂Hom z.val.1 z.val.2 (X a)) (X ()) = 0
  rw [eval₂Hom_X']
  exact IsReduced.eq_zero _ ⟨2, hz⟩

/-- The element two is an actual point of the thickened origin. -/
def two : Chart.Point (candidate.relation false) (ZMod 4) :=
  ⟨(Int.castRingHom _, fun _ => 2), by
    intro q
    change eval₂Hom (Int.castRingHom (ZMod 4)) (fun _ : Unit => 2) (X () ^ 2) = 0
    rw [map_pow, eval₂Hom_X']
    decide⟩

/-- Only one direction preserves the relation. The witness against the
other is a solution on a nonreduced coefficient ring. -/
theorem stable_pair :
    candidate.substitute (i := true) (j := false) () (candidate.relation false ()) ∈
      Chart.relations (candidate.relation true) ∧
    candidate.substitute (i := false) (j := true) () (candidate.relation true ()) ∉
      Chart.relations (candidate.relation false) := by
  constructor
  · apply (candidate.stable_iff_points _ _).mpr
    intro S _ z
    have hz : eval₂Hom z.val.1 z.val.2 (X ()) = 0 := z.property ()
    change eval₂Hom z.val.1 (fun a => eval₂Hom z.val.1 z.val.2 (X a)) (X () ^ 2) = 0
    rw [map_pow, eval₂Hom_X', hz, zero_pow (by decide : 2 ≠ 0)]
  · intro h
    have hz := (candidate.stable_iff_points _ _).mp h (ZMod 4) two
    change eval₂Hom two.val.1 (fun a => eval₂Hom two.val.1 two.val.2 (X a)) (X ()) = 0 at hz
    rw [eval₂Hom_X', eval₂Hom_X'] at hz
    exact (by decide : (2 : ZMod 4) ≠ 0) hz

end SHIGURE.Reconstruction.Geometry.Thickening
