import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Detector checks on complete records (Example 22.2b)

## Implementation notes

Both modes use the same two labels. Selecting the code for an exact empty
list gives a uniformly accepting matching observation at every object.
We vary only the observable residual to isolate the soundness test.
A separate nonempty observation tests signs, order and off-family queries.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open Circuit

/-- The signed pattern checks membership, a relation and absence of an identification. -/
def probe : Datum Bool :=
  [(.member false, true), (.related false false, true), (.identified false false, false)]

/-- The same observation is sensitive to both the relation bit and the negative sign. -/
theorem probe_pair :
    Matches probe (marked true false) ∧
      ¬ Matches probe (marked false false) ∧ ¬ Matches probe (marked true true) := by
  have bits (r i : Bool) : Matches probe (marked r i) ↔ r = true ∧ i = false := by
    simp only [probe, matches_cons, matches_nil, Query.member_iff, Query.related_iff,
      Query.identified_iff]
    change (True ↔ True) ∧
      (True ∧ True ∧ r = true ∧ false = false ∧ false = false ↔ True) ∧
      (True ∧ True ∧ i = true ∧ false = false ∧ false = false ↔ false = true) ∧ True ↔ _
    simp
  simp [bits]

/-- With unrestricted relations, losing either endpoint changes binary observations.
Membership itself also distinguishes the two endpoints. -/
theorem endpoint_pair :
    let c : Configuration Bool := ⟨fun x => x = false, fun _ _ => True, fun _ _ => True⟩
    (Query.member false).holds c ∧ ¬ (Query.member true).holds c ∧
      (Query.related false false).holds c ∧ ¬ (Query.related true false).holds c ∧
      (Query.identified false false).holds c ∧ ¬ (Query.identified false true).holds c := by
  simp [Query.member_iff, Query.related_iff, Query.identified_iff]

/-- Disjunction tests both branches. Exact recognition distinguishes a changed order
and a second copy of the same probe. -/
theorem code_pair :
    let p : Code Bool := .either (.exactly []) (.exactly probe)
    p.Accepts [] ∧ p.Accepts probe ∧ ¬ p.Accepts probe.reverse ∧
      ¬ p.Accepts (probe ++ probe) := by
  simp [Code.either_iff, Code.exactly_iff, probe]

/-- Changing only one of the two readings defeats consistency, even for labels
that are never selected on the complete object. -/
theorem sensor_pair :
    sensors.Valid equations ∧
      ¬ Sensors.Valid { sensors with answers := fun _ _ _ => False } equations ∧
      ¬ sensors.Valid { equations with detects := fun _ _ _ => False } :=
  ⟨sensors_valid,
    fun h => (h.bits () false []).mpr ((Code.exactly_iff [] []).mpr rfl),
    fun h => (h.input () false [] rfl false).mpr ⟨rfl, rfl⟩⟩

/-- Select the other label and keep the same term evaluations and all probe tables. -/
def alert : Equations laws := { equations with detector := fun _ => false }

/-- A constant residual at every object and Atom, with zero symbolic coordinates. -/
def instrument (r : ℤ) : Context (names ℤ).Reading (names ℤ).Arrow (names ℤ).Obs :=
  { context ℤ with read := fun _ k => match k with
    | .symbolic _ _ => (0 : ℤ)
    | .residual _ _ _ => r }

/-- Both parallel arrows retain the same readings. -/
theorem instrument_valid (r : ℤ) : (instrument r).Valid :=
  ⟨arrows_valid, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Select the empty-list detector on the six-layer model. -/
def detected (m : Mode) (r : ℤ) : Entries (names ℤ) :=
  { (exampleRecord m ℤ).data with equations := alert, context := instrument r }

/-- The failure predicate only sees the residual coordinates. -/
theorem fails_iff_ne (m : Mode) (r : ℤ) (o : Tagged) :
    (detected m r).Fails o () ↔ r ≠ 0 := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · exact fun h => ⟨(), true, h⟩

/-- Even the empty list forces an actual nonzero residual. The converse uses the
same table at every object, with any matching signed datum. -/
theorem sound_iff_ne (m : Mode) (r : ℤ) :
    sensors.Sound alert operations.formation.config (detected m r).Fails ↔ r ≠ 0 := by
  constructor
  · intro h
    let o : Tagged := (marked false false, false)
    exact (fails_iff_ne m r o).mp
      (h () o [] (matches_nil _) ((Code.exactly_iff [] []).mpr rfl))
  · exact fun h _ o _ _ _ => (fails_iff_ne m r o).mpr h

/-- All remaining conditions of the full six-layer record are unchanged. -/
theorem detected_iff (m : Mode) (r : ℤ) : (detected m r).Valid true ↔ r ≠ 0 := by
  refine ⟨fun h => (sound_iff_ne m r).mp h.sound, fun h => ?_⟩
  exact { (exampleRecord m ℤ).valid with
    equations := ⟨equations_valid.unique, equations_valid.holds⟩
    sensors := ⟨sensors_valid.bits, sensors_valid.input⟩
    sound := (sound_iff_ne m r).mpr h
    context := instrument_valid r }

/-- The empty-list detector is legitimate at one and invalid at zero. -/
theorem detection_pair (m : Mode) :
    (detected m 1).Valid true ∧ ¬ (detected m 0).Valid true :=
  ⟨(detected_iff m 1).mpr one_ne_zero, fun h => (detected_iff m 0).mp h rfl⟩

/-- On the original zero table even changing just the label invalidates the record. -/
theorem changed_label (m : Mode) :
    ¬ Entries.Valid { (exampleRecord m ℤ).data with equations := alert } true := by
  intro h
  obtain ⟨_, _, hne⟩ := h.sound () (marked true true, true) [] (matches_nil _)
    ((Code.exactly_iff [] []).mpr rfl)
  exact hne rfl

end SHIGURE.Reconstruction.Geometry.Examples
