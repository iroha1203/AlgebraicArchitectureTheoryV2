import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Rejecting malformed primitive answers before any comparison (Example 22.2b)

## Implementation notes

The same two-point structure tests both successful and failed recovery.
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
        equations := { equations with eval := fun _ t _ => t } } true :=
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
    let b : Base Bool Bool := ⟨false, id, fun p => p.2 = false, fun a => a = false⟩
    b.Valid ∧ ¬ Entries.Valid { (exampleRecord m ℤ).data with base := b } true := by
  intro b
  refine ⟨⟨fun _ => Iff.rfl, Set.toFinite _⟩, ?_⟩
  exact fun h => (Ne.symm Bool.false_ne_true) (((replace_base_iff m ℤ b).mp h).2 true)

end SHIGURE.Reconstruction.Geometry.Examples
