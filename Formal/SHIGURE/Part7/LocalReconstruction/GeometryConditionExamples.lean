import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExamples

/-! # Availability and principal classes of extra choices (Example 22.2b)

## Implementation notes

The same noninvertible projection admits distinct auxiliary choices.
Forgetting a choice identifies its representatives, while changing an
explicit chart identification changes the principal class. Requiring
a two-sided inverse gives a composable candidate that fails availability.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

universe u v

/-- A proposed presentation retains a two-sided inverse. It admits identity
and composite presentations even when some arrows are unrepresented. -/
def inverseChoices (C : Type u) [Category.{v} C] : ChoiceData C where
  Extra {X Y} f := {g : Y ⟶ X // f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y}
  unit X := ⟨𝟙 X, Category.id_comp _, Category.id_comp _⟩
  comp f g a b := by
    refine ⟨b.val ≫ a.val, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc g, b.property.1, Category.id_comp, a.property.1]
    · rw [Category.assoc, ← Category.assoc a.val, a.property.2, Category.id_comp, b.property.2]

/-- The same projection admits invariant identifications but no inverse.
Thus closure under composition and units does not imply availability. -/
theorem availability_pair (m : Mode) :
    (witnesses m).val.Available ∧
      ¬ (inverseChoices (Record.{0,0} m true Unit)).Available := by
  refine ⟨(witnesses m).property, ?_⟩
  intro h
  obtain ⟨g, h₁, h₂⟩ := h (projection m)
  exact projection_not_iso m ⟨⟨g, h₁, h₂⟩⟩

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
