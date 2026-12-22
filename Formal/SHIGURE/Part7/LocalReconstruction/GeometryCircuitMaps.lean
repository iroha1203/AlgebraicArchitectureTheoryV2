import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCircuits

/-! # Transport of finite tests along an Atom bijection (Example 22.2b)

## Implementation notes

The order and polarity of a probe, and the branching of the detector,
remain visible. Transport acts only on the individual Atom names.
Consequently even exact templates are preserved in both directions.
-/

namespace SHIGURE.Reconstruction.Geometry.Circuit

universe u

variable {A B C : Type u}

/-- Transport Atom names without changing the kind of question. -/
def Query.transport (e : A ≃ B) : Query A → Query B
  | .member x => .member (e x)
  | .related x y => .related (e x) (e y)
  | .identified x y => .identified (e x) (e y)

/-- Every primitive bit is unchanged by simultaneous transport. -/
theorem Query.holds_iff (e : A ≃ B) (q : Query A) (c : Configuration A) :
    (q.transport e).holds (c.transport e) ↔ q.holds c := by
  obtain ⟨hm, hr, hi⟩ := (c.transport_eq_iff e (c.transport e)).mp rfl
  cases q with
  | member x => exact (hm x).symm
  | related x y => exact (and_congr (hm x) (and_congr (hm y) (hr x y))).symm
  | identified x y => exact (and_congr (hm x) (and_congr (hm y) (hi x y))).symm

/-- A transported datum has exactly the same sequence of signs. -/
def move (e : A ≃ B) (d : Datum A) : Datum B :=
  d.map fun p => (p.1.transport e, p.2)

/-- Identity transport keeps every occurrence, including repeated ones. -/
theorem move_refl (d : Datum A) : move (Equiv.refl A) d = d := by
  induction d with
  | nil => rfl
  | cons p d h =>
    rcases p with ⟨q, b⟩
    cases q <;> exact congrArg (List.cons _) h

/-- Composite transport computes the next probe at the intermediate Atom names. -/
theorem move_trans (e : A ≃ B) (g : B ≃ C) (d : Datum A) :
    move (e.trans g) d = move g (move e d) := by
  induction d with
  | nil => rfl
  | cons p d h =>
    rcases p with ⟨q, b⟩
    cases q <;> exact congrArg (List.cons _) h

/-- Taking the inverse bijection recovers the original probe. -/
theorem move_symm (e : A ≃ B) (d : Datum A) : move e.symm (move e d) = d := by
  rw [← move_trans, Equiv.self_trans_symm, move_refl]

/-- The match condition is preserved and reflected, including all negative observations. -/
theorem matches_iff (e : A ≃ B) (d : Datum A) (c : Configuration A) :
    Matches (move e d) (c.transport e) ↔ Matches d c := by
  induction d with
  | nil => exact iff_of_true (matches_nil _) (matches_nil _)
  | cons p d h =>
    rcases p with ⟨q, b⟩
    change Matches ((q.transport e, b) :: move e d) _ ↔ _
    rw [matches_cons, matches_cons q, Query.holds_iff, h]

/-- Relabel the probe at every leaf of a finite detector. -/
def Code.transport (e : A ≃ B) : Code A → Code B
  | .reject => .reject
  | .exactly d => .exactly (move e d)
  | .either p q => .either (p.transport e) (q.transport e)

/-- Identity transport retains the entire syntax tree. -/
theorem Code.transport_refl (p : Code A) : p.transport (Equiv.refl A) = p := by
  induction p with
  | reject => rfl
  | exactly d => exact congrArg exactly (move_refl d)
  | either _ _ h k => exact congrArg₂ either h k

/-- Composition preserves the syntax at every branch. -/
theorem Code.transport_trans (p : Code A) (e : A ≃ B) (g : B ≃ C) :
    p.transport (e.trans g) = (p.transport e).transport g := by
  induction p with
  | reject => rfl
  | exactly d => exact congrArg exactly (move_trans e g d)
  | either _ _ h k => exact congrArg₂ either h k

/-- All acceptance bits agree, with no finiteness condition on either Atom type. -/
theorem Code.accepts_iff (p : Code A) (e : A ≃ B) (d : Datum A) :
    (p.transport e).Accepts (move e d) ↔ p.Accepts d := by
  induction p with
  | reject => exact iff_of_false (reject_never _) (reject_never _)
  | exactly x =>
    change (exactly (move e x)).Accepts _ ↔ _
    rw [exactly_iff, exactly_iff]
    exact (Function.LeftInverse.injective (move_symm e)).eq_iff
  | either _ _ h k => exact or_congr h k

end SHIGURE.Reconstruction.Geometry.Circuit
