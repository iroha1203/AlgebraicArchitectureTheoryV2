import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedExamples
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedMaps

/-! # A comparison that loses one intersection entry (Example 22.2b)

## Implementation notes

The empty subset cannot contain the whole two-point set. Changing the
rule on just this input therefore leaves all actual lower bounds, lifts
and designated diagrams intact. Keeping the basic record fixed lets us
test the very same identity components against the two complete rules.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Visibility

open CategoryTheory

/-- At base bottom, choose bottom for the two copies of top. -/
def changedMeet : Overlap.Rule names.Ctx :=
  Function.update meet (⊥, ⊤, ⊤) ⊥

/-- The two rules disagree at exactly one triple of context names. -/
theorem changedMeet_eq_iff (t : names.Ctx × names.Ctx × names.Ctx) :
    changedMeet t = meet t ↔ t ≠ (⊥, ⊤, ⊤) := by
  constructor
  · intro h e
    subst t
    have he := (Function.update_self (⊥, ⊤, ⊤) ⊥ meet).symm.trans h
    exact Bool.false_ne_true (congrArg Prod.fst he)
  · exact fun h => Function.update_of_ne h _ _

/-- Even the first inclusion alone excludes the exceptional input. -/
theorem changedMeet_of_arrow {b x : names.Ctx} (f : Arrow x b) (y : names.Ctx) :
    changedMeet (b, x, y) = meet (b, x, y) := by
  apply (changedMeet_eq_iff _).mpr
  intro h
  cases h
  exact (show ¬ (⊤ : names.Ctx) ≤ ⊥ by decide) f.down

/-- Every actual common refinement and every face of the two-patch cover
still passes the original intersection tests. -/
theorem changedMeet_valid : Overlap.Valid (coverage ∅ Set.univ) changedMeet where
  lower b x y hx hy := by
    rw [changedMeet_of_arrow hx]
    exact (overlap_valid ∅ Set.univ).lower b x y hx hy
  lift b x y z hx hy l r := by
    rw [changedMeet_of_arrow hx]
    exact (overlap_valid ∅ Set.univ).lift b x y z hx hy l r
  pair p hp i j := by
    rw [changedMeet_of_arrow (p.inclusion i)]
    exact (overlap_valid ∅ Set.univ).pair p hp i j
  triple p hp i j k := by
    rw [changedMeet_of_arrow (composition.mul (p.left i j) (p.inclusion i))]
    exact (overlap_valid ∅ Set.univ).triple p hp i j k

/-- A second refinement of the very same six-layer record in either mode. -/
def changedPatch (m : Mode) : Refined m false Unit :=
  ⟨(twoPatch m).basic, changedMeet, changedMeet_valid⟩

/-- The identity comparison transports all demands, visibility bits and
selected diagrams to the record with the changed rule. -/
theorem identity_covers (m : Mode) :
    let a := Components.identity (twoPatch m).basic
    (twoPatch m).basic.data.coverage.Preserves (changedPatch m).basic.data.coverage
      a.context.arrows a.need :=
  (Components.valid_id (twoPatch m).basic).coverage

/-- On the original two-patch record the identity respects every rule entry. -/
theorem identity_preserves (m : Mode) :
    (twoPatch m).Preserves (twoPatch m) (Components.identity (twoPatch m).basic) :=
  Refined.preserves_id _

/-- The unmodified components fail the additional test at the exceptional input. -/
theorem identity_not_preserves (m : Mode) :
    ¬ (twoPatch m).Preserves (changedPatch m) (Components.identity (twoPatch m).basic) := by
  intro h
  have he : changedMeet (⊥, ⊤, ⊤) = meet (⊥, ⊤, ⊤) :=
    (h (⊥ : names.Ctx) (⊤ : names.Ctx) (⊤ : names.Ctx)).symm
  exact (changedMeet_eq_iff _).mp he rfl

/-- With the original choice at both ends, the ordinary identity lifts uniquely. -/
theorem identity_unique_lift (m : Mode) :
    ∃! f : twoPatch m ⟶ twoPatch m,
      (Refined.forget m false Unit).map f = 𝟙 (twoPatch m).basic :=
  (Refined.lift_iff (X := twoPatch m) (Y := twoPatch m) (𝟙 _)).mpr (identity_preserves m)

/-- No comparison with the changed target can forget to the same identity arrow. -/
theorem identity_no_lift (m : Mode) :
    ¬ ∃ f : twoPatch m ⟶ changedPatch m,
      (Refined.forget m false Unit).map f = 𝟙 (twoPatch m).basic := by
  rintro ⟨f, hf⟩
  have e : f.val = Components.identity (twoPatch m).basic :=
    congrArg (fun g : (twoPatch m).basic ⟶ (changedPatch m).basic => g.val) hf
  exact identity_not_preserves m (e ▸ f.property.2)

/-- The missing lift witnesses failure of fullness in both comparison conventions. -/
theorem forget_not_full (m : Mode) : ¬ (Refined.forget.{0,0} m false Unit).Full := by
  intro h
  exact identity_no_lift m (h.map_surjective (X := twoPatch m) (Y := changedPatch m) (𝟙 _))

end SHIGURE.Reconstruction.Geometry.Examples.Visibility
