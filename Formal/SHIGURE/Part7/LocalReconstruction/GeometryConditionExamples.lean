import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExamples

/-! # Availability and principal classes of extra choices (Example 22.2b)

## Implementation notes

The same noninvertible projection admits distinct auxiliary choices.
Forgetting a choice identifies its representatives, while changing an
explicit chart identification changes the principal class.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- The concrete comparison has choices. A proposed family missing this very arrow
cannot be a presentation of all comparisons. -/
theorem availability_pair (m : Mode) :
    Nonempty ((witnesses m).Extra (projection m)) ∧
      ¬ ∃ P : Choices (Record.{0,0} m true Unit), IsEmpty (P.Extra (projection m)) := by
  refine ⟨(witnesses m).available _, ?_⟩
  rintro ⟨P, h⟩
  exact h.false (Classical.choice (P.available (projection m)))

/-- Equality of principal maps forgets auxiliary identifications but still distinguishes
different explicit chart links. -/
theorem principal_pair :
    ∃ a b c : (witnesses .explicit).Representative
      (exampleRecord .explicit (ℤ × ℤ)) (exampleRecord .explicit ℤ),
      a ≠ b ∧ ((witnesses .explicit).same _ _).r a b ∧
        ¬ ((witnesses .explicit).same _ _).r a c := by
  obtain ⟨a, b, hab, _, ha, hb⟩ := different_choices .explicit
  obtain ⟨e⟩ := (witnesses .explicit).available exchanged
  exact ⟨a, b, ⟨exchanged, e⟩, hab, ha.trans hb.symm,
    fun h => exchange_distinct (h.symm.trans ha)⟩

end SHIGURE.Reconstruction.Geometry.Examples
