import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionRecovery
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChangedBit
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryFamilyQueries
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedActionQueries
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedRawQueries

/-! # Observable failures of signed query matches in Example 22.2b

## Implementation notes

Use the signed projection with a noninjective source and coefficient map.
Tests for different layers can be mixed. For actual actions the two maps
agree on designated arrows but differ on a constant triple. The difference
survives passage to classes and is visible in a finite input fragment for
composition. Neither example singles out an auxiliary choice.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory SignedQuery

/-- Reversing a local datum uses both the returned name and the stored value.
Querying a different value in the very same fiber fails in both modes. -/
theorem datum_pair (m : Mode) (d : Bool) :
    let f := signedProjection m d
    answer f (.reverse (.datum () ⟨(), false⟩) (.datum () ⟨(), false⟩)) ∧
      ¬ answer f (.reverse (.datum () ⟨(), false⟩) (.datum () ⟨(), true⟩)) := by
  intro f
  constructor
  · cases m <;> exact (reverse_iff _ _ _).2 rfl
  · intro h
    have k := (reverse_iff _ _ _).1 h
    have n : Reverse.datum (D := names (ℤ × ℤ)) () ⟨(), false⟩ =
        .datum () ⟨(), true⟩ := by cases m <;> exact k
    exact Bool.false_ne_true (eq_of_heq (Sigma.mk.inj (eq_of_heq (Reverse.datum.inj n).2)).2)

/-- The Atom graph is the identity, independently of the collapse of the source.
An empty family cannot match a family with the distinguished point. -/
theorem family_pair (m : Mode) (d : Bool) :
    let f := signedProjection m d
    answer f (.forward (.family (fun _ => False)) (.family (fun _ => False))) ∧
      ¬ answer f (.forward (.family (fun _ => False)) (.family (fun x => x = false))) := by
  intro f
  refine ⟨(forward_iff _ _ _).2 rfl, fun h => ?_⟩
  obtain ⟨_, hfalse, _⟩ := (family_iff _ _ _ |>.mp h false).mp rfl
  exact hfalse

/-- A typed forward match cannot be replaced by one between different sorts. -/
theorem source_pair (m : Mode) (d : Bool) :
    let f := signedProjection m d
    answer f (.forward (.source true) (.source false)) ∧
      ¬ answer f (.forward (.source true) (.atom false)) := by
  intro f
  exact ⟨(forward_iff _ _ _).2 rfl, fun h => nomatch (forward_iff _ _ _).1 h⟩

/-- The same positive and negative raw bits after quotienting the signed tables. -/
theorem local_datum_pair (m : Mode) (d : Bool) :
    let P := SignedRecord.presentation.{0,0} m true d Unit
    let Q := SignedRecord.choices.{0,0} m true d Unit
    let X := signedRecord m d (ℤ × ℤ)
    let Y := signedRecord m d ℤ
    let a := Q.classEquiv P X Y (signedProjection m d)
    let e := pull (P.realize_read X) (P.realize_read Y)
    let q := fun b : Bool => SignedQuery.reverse (D := names (ℤ × ℤ)) (E := names ℤ) (m := m)
      (.datum () ⟨(), false⟩) (.datum () ⟨(), b⟩)
    onClass P a (e (q false)) ∧ ¬ onClass P a (e (q true)) :=
  onClass_pair (SignedRecord.presentation m true d Unit) (signedProjection m d)
    (.reverse (.datum () ⟨(), false⟩) (.datum () ⟨(), false⟩))
    (.reverse (.datum () ⟨(), false⟩) (.datum () ⟨(), true⟩)) (datum_pair m d)

namespace FiberActions

/-- The same arbitrary triple detects a changed bit on the enlarged format. -/
theorem action_pair (d : Bool) :
    let q := SignedQuery.support (D := names (ℤ × ℤ)) (E := names ℤ)
      () () (constant false) () () false false
    answer (signedProjection .explicit d) q ∧ ¬ answer (flippedProjection d) q := by
  intro q
  have test (f : signedRecord .explicit d (ℤ × ℤ) ⟶ signedRecord .explicit d ℤ) :
      answer f q ↔ cell f := by
    rw [cell_iff]
    exact (support_iff_action f (constant false) () () false false).trans
      (ActionBlock.graph_iff (X := realizationTypes.Support) (i := ()) (j := ())
        (SignedRecord.action f (constant false)).support false false)
  exact ⟨(test _).2 (cells_differ d).1, fun h => (cells_differ d).2 ((test _).1 h)⟩

/-- A sufficient finite input fragment distinguishes the classes even though
none of their designated actions separates them. -/
theorem finite_difference (d : Bool) :
    let P := SignedRecord.actionPresentation.{0,0} true d Unit
    let Q := SignedRecord.choices.{0,0} .explicit true d Unit
    let a := Q.classEquiv P _ _ (signedProjection .explicit d)
    let b := Q.classEquiv P _ _ (flippedProjection d)
    ∃ D, localFragment P a D ≠ localFragment P b D := by
  intro P Q a b
  obtain ⟨D, h, _⟩ := changed_bit P (signedProjection .explicit d) (flippedProjection d)
    (.support () () (constant false) () () false false) (action_pair d).1 (action_pair d).2
  exact ⟨D, h⟩

end FiberActions

end SHIGURE.Reconstruction.Geometry.Examples
