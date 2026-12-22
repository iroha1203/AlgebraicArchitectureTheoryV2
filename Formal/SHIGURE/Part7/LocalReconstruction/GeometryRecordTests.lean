import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Rejecting malformed primitive answers before any comparison (Example 22.2b)

## Implementation notes

The same tagged structure tests both successful and failed recovery.
Changing one identity or one evaluation isolates the violated equation
while preserving all the primitive carrier declarations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- A format deciding a Boolean entry must distinguish at least two answer families.
The singleton-query presentation does so, while no format with only one possible
answer can reconstruct the same primitive slot. -/
theorem format_pair :
    (Rows.point Bool).assemble.symm false ≠ (Rows.point Bool).assemble.symm true ∧
      ¬ ∃ t : Rows.{0,0} Bool, Subsingleton t.Data := by
  refine ⟨fun h => Bool.false_ne_true ((Rows.point Bool).assemble.symm.injective h), ?_⟩
  rintro ⟨t, h⟩
  letI := h
  exact Bool.false_ne_true (t.assemble.symm.injective (Subsingleton.elim _ _))

/-- With identical observables a false identity arrow invalidates the context. -/
theorem context_pair :
    (context ℤ).Valid ∧
      ¬ Context.Valid { context ℤ with compose := { arrows with unit := fun _ => false } } :=
  ⟨context_valid ℤ, fun h => arrows_invalid h.category⟩

/-- The two endomorphisms at the context cannot be exchanged by a functor.
The identity reading does preserve both composition and the unit. -/
theorem arrow_pair :
    (OnArrows.identity (names ℤ).Arrow).Preserves arrows arrows ∧
      ¬ OnArrows.Preserves (E := (names ℤ).Arrow) (F := (names ℤ).Arrow)
        ⟨id, fun x => !x⟩ arrows arrows :=
  ⟨OnArrows.preserves_id _, fun h => Bool.false_ne_true (h.unit ())⟩

/-- Complete answers on the same carriers, distinguished by the evaluation of a law. -/
theorem entries_pair (m : Mode) :
    (exampleRecord m ℤ).data.Valid true ∧
      ¬ Entries.Valid { (exampleRecord m ℤ).data with
        equations := { equations with eval := fun _ t _ y => t = y } } true :=
  ⟨(exampleRecord m ℤ).valid, fun h => evaluation_invalid h.equations⟩

/-- On the complete two-point realization every Atom is read. Replacing the base
requires exactly its own extraction and finiteness tests and selection of both Atoms. -/
theorem replace_base_iff (m : Mode) (R : Type) [CommRing R] (b : Base Bool Bool) :
    Entries.Valid { (exampleRecord m R).data with base := b } true ↔
      b.Valid ∧ ∀ a, b.member a := by
  constructor
  · exact fun h => ⟨h.base, fun a => h.realization.selected () false a trivial⟩
  · rintro ⟨hb, ha⟩
    exact { (exampleRecord m R).valid with
      base := hb
      realization := { realization_valid with selected := fun _ _ a _ => ha a } }

/-- The singleton is a valid finite extraction by itself. It fails only when
the support of the realization reads the other Atom. -/
theorem missing_atom (m : Mode) :
    let b : Base Bool Bool := ⟨false, id, Admission.direct fun _ a => a = false, fun a => a = false⟩
    b.Valid ∧ ¬ Entries.Valid { (exampleRecord m ℤ).data with base := b } true := by
  intro b
  refine ⟨⟨fun a => (Admission.direct_iff (fun _ a => a = false) false a).symm,
    Set.toFinite _⟩, ?_⟩
  exact fun h => (Ne.symm Bool.false_ne_true) (((replace_base_iff m ℤ b).mp h).2 true)

/-- Two defined values at a single input violate functionality even when
both terms have a common value at every designated input. -/
theorem multivalued :
    ¬ Equations.Valid { equations with eval := fun _ _ _ _ => True } :=
  fun h => Bool.false_ne_true (h.unique () true true false true trivial trivial)

/-- A required coordinate cannot request an optional or derived law.
The test does not depend on whether a given input is detected. -/
theorem role_pair (m : Mode) :
    (exampleRecord m ℤ).data.Valid true ∧
    ¬ Entries.Valid { (exampleRecord m ℤ).data with
      equations := { equations with role := fun _ => .optional } } true ∧
    ¬ Entries.Valid { (exampleRecord m ℤ).data with
      equations := { equations with role := fun _ => .derived } } true := by
  refine ⟨(exampleRecord m ℤ).valid, ?_, ?_⟩ <;> intro h <;>
    cases (h.role ()).1 () true trivial

namespace Roles

/-- Reassign the role without changing the term or detector inputs. -/
def named (r : Role) : Equations laws := { equations with role := fun _ => r }

/-- The two visibility tables differ only at the coordinate of the false Atom.
Neither table requests any equation coordinate. -/
def witnessOnly (b : Bool) : Coverage (names ℤ).Need (names ℤ).Arrow where
  required _ n := n = .witness () false
  visible _ n := n = .witness () false ∨ n = .context () ∨
    (n = .equation () false ∧ b = true)
  chosen d := d = cover

/-- All visibility, face and root tests on the chosen diagram pass for either bit. -/
theorem covered (b : Bool) :
    (witnessOnly b).Valid arrows Declarations.Need.allowPair Declarations.Need.context := by
  intro d h
  change d = cover at h
  subst d
  exact ⟨(coverage_valid ℤ cover rfl).1, fun _ hn => Or.inl ⟨(), Or.inl hn⟩,
    fun _ _ => Or.inr (Or.inl rfl)⟩

/-- The bit for an unrequested coordinate is still subject to its role. -/
theorem active_iff (r : Role) (b : Bool) :
    ByRole.Active (named r) ((witnessOnly b).visible ()) ↔ (b = true → r = .required) := by
  constructor
  · exact fun h hb => h () false (Or.inr (Or.inr ⟨rfl, hb⟩))
  · intro h i x p
    rcases p with h' | h' | ⟨_, hb⟩
    · cases h'
    · cases h'
    · exact h hb

/-- A single visible witness and root have a unique typed preimage for any role. -/
theorem typed (r : Role) :
    ∃! p : ByRole (names ℤ) (named r), p.read = (witnessOnly false).visible () :=
  (ByRole.active_iff _ _).mp ((active_iff _ _).mpr fun h => False.elim (Bool.false_ne_true h))

/-- The positive equation observation for an optional law cannot come from any
typed visibility profile, even in the presence of the corresponding witness. -/
theorem untyped :
    ¬ ∃ p : ByRole (names ℤ) (named .optional), p.read = (witnessOnly true).visible () := by
  rintro ⟨p, h⟩
  have q := (active_iff .optional true).mp (h ▸ p.active_read) rfl
  cases q

/-- Keep all other fields of the example, including the single cover. -/
def entries (m : Mode) (r : Role) (b : Bool) : Entries (names ℤ) :=
  { (exampleRecord m ℤ).data with equations := named r, coverage := witnessOnly b }

/-- The full record is valid precisely when the same one-bit implication holds. -/
theorem valid_iff (m : Mode) (r : Role) (b : Bool) :
    (entries m r b).Valid true ↔ (b = true → r = .required) := by
  refine ⟨fun h => (active_iff r b).mp (h.role ()).2, fun hb => ?_⟩
  refine { (exampleRecord m ℤ).valid with
    equations := ⟨equations_valid.unique, equations_valid.holds⟩
    sensors := ⟨sensors_valid.bits, sensors_valid.input⟩
    sound := (exampleRecord m ℤ).valid.sound
    coverage := covered b
    role := fun _ => ⟨?_, (active_iff r b).mpr hb⟩ }
  intro i x h
  cases h

/-- Requiring just a witness allows any role. The visible equation bit
distinguishes the required law from the two other roles. -/
theorem witness_role (m : Mode) :
    (∀ r, (entries m r false).Valid true) ∧
      (entries m .required true).Valid true ∧
      ¬ (entries m .optional true).Valid true ∧ ¬ (entries m .derived true).Valid true := by
  refine ⟨fun r => (valid_iff _ _ _).mpr fun h => False.elim (Bool.false_ne_true h),
    (valid_iff _ _ _).mpr fun _ => rfl, ?_, ?_⟩ <;> intro h <;>
    cases (valid_iff _ _ _).mp h rfl

/-- The domain test itself succeeds and fails on the same carrier, role and witness. -/
theorem active_pair :
    ByRole.Active (named .derived) ((witnessOnly false).visible ()) ∧
      ¬ ByRole.Active (named .derived) ((witnessOnly true).visible ()) := by
  refine ⟨(active_iff _ _).mpr fun h => False.elim (Bool.false_ne_true h), ?_⟩
  intro h
  cases (active_iff _ _).mp h rfl

end Roles

end SHIGURE.Reconstruction.Geometry.Examples
