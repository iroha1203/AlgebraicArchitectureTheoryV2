import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Actual equalizers and failure of root recovery (Example 22.2b)

## Implementation notes

In the chart ℤ[X]/(X) evaluation at zero separates the two constant
sections. On a repeated identity cover the two pieces must agree. On the
empty family the overlap tests are vacuous and the same two constants
witness the failure of uniqueness. All the diagrams used for gluing
satisfy the face equations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- Repeat the same identity chart over an arbitrary set of names. -/
def repeated (I : Type) : Cover (fun _ _ : Unit => Bool) where
  root := ()
  Index := I
  piece _ := ()
  pair _ _ := ()
  triple _ _ _ := ()
  inclusion _ := true
  left _ _ := true
  right _ _ := true
  first _ _ _ := true
  outer _ _ _ := true
  last _ _ _ := true

/-- Repetition satisfies every face test, also for the empty diagram. -/
theorem repeated_valid (I : Type) : (repeated I).Valid arrows :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Changing only the second overlap leg violates the square at its actual arrow. -/
theorem faces_pair :
    cover.Valid arrows ∧ ¬ Cover.Valid { cover with right := fun _ _ => false } arrows :=
  ⟨(coverage_valid ℤ cover rfl).1, fun h => Bool.false_ne_true (h.pair () ()).symm⟩

/-- The zero point distinguishes the two constant sections even after quotienting. -/
theorem constants_distinct : (0 : (raw ℤ).Sections ()) ≠ 1 := by
  intro h
  let f : (raw ℤ).Sections () →+* ℤ := Chart.evaluate _ Chart.zero_point
  exact zero_ne_one ((map_zero f).symm.trans ((congrArg f h).trans (map_one f)))

/-- Distinct constant sections at the two names of the repeated identity chart. -/
def different (i : Bool) : (raw ℤ).Sections () := if i then 1 else 0

/-- The same two pieces accept equal constants and reject unequal ones. -/
theorem overlap_pair :
    (raw ℤ).Matches (raw_valid ℤ) (repeated Bool) (fun _ => 0) ∧
      ¬ (raw ℤ).Matches (raw_valid ℤ) (repeated Bool) different := by
  constructor
  · exact fun i j => (map_zero _).trans (map_zero _).symm
  · intro h
    have e := h false true
    change (raw ℤ).restrict (raw_valid ℤ) (i := ()) (j := ()) true 0 =
      (raw ℤ).restrict (raw_valid ℤ) (i := ()) (j := ()) true 1 at e
    exact constants_distinct ((map_zero _).symm.trans (e.trans (map_one _)))

/-- Root recovery succeeds on the specified singleton and fails on the empty cover. -/
theorem extension_pair :
    (raw ℤ).Extends (raw_valid ℤ) cover ∧
      ¬ (raw ℤ).Extends (raw_valid ℤ) (repeated Empty) := by
  refine ⟨extend ℤ, ?_⟩
  intro h
  obtain ⟨_, _, hu⟩ := h (fun _ => 0) (fun i => Empty.elim i)
  exact constants_distinct ((hu 0 (fun i => Empty.elim i)).trans
    (hu 1 (fun i => Empty.elim i)).symm)

end SHIGURE.Reconstruction.Geometry.Examples
