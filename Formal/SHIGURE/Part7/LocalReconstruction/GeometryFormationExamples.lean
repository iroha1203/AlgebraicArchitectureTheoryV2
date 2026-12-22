import Formal.SHIGURE.Part7.LocalReconstruction.GeometryStructure

/-! # Distinct formations and a functorial but invalid action (Example 22.2b)

## Implementation notes

A Boolean tag distinguishes two names over each configuration. The
tag can later be forgotten by a noninvertible object map. Switching
the Atom action when the tags differ preserves identities and composition
but can destroy any one of the three endpoint predicates.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- Two names for every configuration on the two Atoms. -/
abbrev Tagged := Configuration Bool × Bool

/-- A unique operation between names with the same configuration. -/
abbrev Step (x y : Tagged) := PLift (x.1 = y.1)

/-- The first name at every configuration is formed. Both names have
a selected structure value and a selected quantity. -/
def operations : Operations Bool Step where
  related F x y := x ∈ F ∧ y ∈ F
  identified F x y := x ∈ F ∧ y ∈ F ∧ x = y
  formation :=
    ⟨Prod.fst, fun x => ⟨Bool, x.2⟩, fun x => ⟨Bool, !x.2⟩, fun c => (c, false)⟩
  compose := ⟨fun _ => ⟨rfl⟩, fun p q => ⟨p.down.trans q.down⟩⟩
  act _ := id

/-- The configuration is retained and the identity actions preserve all entries. -/
theorem operations_valid : operations.Valid where
  support _ _ _ h := h.elim id fun p => ⟨p.1, p.2.1⟩
  formation _ := rfl
  action {i j} f := by
    change i.1.Preserves j.1 id
    rw [f.down]
    exact Configuration.preserves_id _
  category := ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _⟩
  unit _ _ := rfl
  mul _ _ _ := rfl

/-- One family, with independent choices of relation and identification. -/
def marked (r i : Bool) : Configuration Bool :=
  ⟨fun _ => True, fun x y => r = true ∧ x = false ∧ y = false,
    fun x y => i = true ∧ x = false ∧ y = false⟩

/-- Equal families with different relations or identifications yield different objects. -/
theorem distinguishes :
    operations.formation.form (marked false false) ≠
      operations.formation.form (marked true false) ∧
    operations.formation.form (marked false false) ≠
      operations.formation.form (marked false true) := by
  constructor
  · intro h
    have e := congrArg (fun c => c.related false false) (operations_valid.form_injective h)
    exact Bool.false_ne_true ((e.mpr ⟨rfl, rfl, rfl⟩).1)
  · intro h
    have e := congrArg (fun c => c.identified false false) (operations_valid.form_injective h)
    exact Bool.false_ne_true ((e.mpr ⟨rfl, rfl, rfl⟩).1)

/-- A single fixed output cannot retain both configurations. -/
theorem constant_invalid :
    ¬ Operations.Valid { operations with formation := { operations.formation with
      form := fun _ => (marked false false, false) } } := by
  intro h
  exact distinguishes.1 (congrArg operations.formation.form
    (h.form_injective (a₁ := marked false false) (a₂ := marked true false) rfl))

/-- Coordinate change on Atoms depending only on the two tags. -/
def switch : Operations Bool Step :=
  { operations with act := fun {x y} _ a => (a ^^ x.2) ^^ y.2 }

/-- Both action laws hold for the switch, even between different names. -/
theorem switch_laws :
    (∀ i a, switch.act (switch.compose.unit i) a = a) ∧
    ∀ {i j k} (p : Step i j) (q : Step j k) a,
      switch.act (switch.compose.mul p q) a = switch.act q (switch.act p a) := by
  constructor
  · rintro ⟨_, b⟩ a
    cases a <;> cases b <;> rfl
  · rintro ⟨_, b⟩ ⟨_, c⟩ ⟨_, d⟩ _ _ a
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The action with both category laws can still lose a member, a related pair,
or an identification. Each test has a failing configuration of its own. -/
theorem switch_fails :
    ¬ (⟨fun x => x = false, fun _ _ => False, fun _ _ => False⟩ : Configuration Bool).Preserves
      ⟨fun x => x = false, fun _ _ => False, fun _ _ => False⟩ Bool.not ∧
    ¬ (marked true false).Preserves (marked true false) Bool.not ∧
    ¬ (marked false true).Preserves (marked false true) Bool.not :=
  ⟨fun h => Bool.false_ne_true (h.member false rfl).symm,
    fun h => Bool.false_ne_true (h.related false false ⟨rfl, rfl, rfl⟩).2.1.symm,
    fun h => Bool.false_ne_true (h.identified false false ⟨rfl, rfl, rfl⟩).2.1.symm⟩

/-- The invalid action is rejected by the full structural test. -/
theorem action_invalid : ¬ switch.Valid := by
  intro h
  have p := h.action (i := (marked true false, false)) (j := (marked true false, true)) ⟨rfl⟩
  exact Bool.false_ne_true (p.related false false ⟨rfl, rfl, rfl⟩).2.1.symm

end SHIGURE.Reconstruction.Geometry.Examples
