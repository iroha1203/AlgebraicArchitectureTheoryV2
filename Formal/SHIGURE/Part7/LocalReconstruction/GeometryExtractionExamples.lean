import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBase

/-! # Extraction does not determine its parameters (Example 22.2b)

## Implementation notes

Both vocabulary choices admit every Atom. The corresponding tables must
still be distinct. Changing only the resolution test then separates two
normalized inputs without changing any of the declared carriers.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- A vocabulary bit that leaves all admission tests unchanged. -/
def vocabulary (b : Bool) : Base Bool Bool :=
  ⟨false, Bool.not,
    ⟨⟨⟨Bool, b⟩, ⟨Bool, false⟩, ⟨Bool, true⟩⟩,
      fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ => True⟩,
    fun _ => True⟩

/-- Either vocabulary gives a finite selected family. -/
theorem vocabulary_valid (b : Bool) : (vocabulary b).Valid :=
  ⟨fun _ => iff_of_true trivial ⟨trivial, trivial, trivial, trivial⟩, Set.finite_univ⟩

/-- Both complete tables answer the extraction questions identically but the
vocabulary query separates them. -/
theorem different_parameters :
    (∀ x a, (vocabulary false).extracts x a ↔ (vocabulary true).extracts x a) ∧
      (Base.rows Bool Bool).assemble.symm ⟨vocabulary false, vocabulary_valid false⟩ ≠
        (Base.rows Bool Bool).assemble.symm ⟨vocabulary true, vocabulary_valid true⟩ := by
  refine ⟨fun _ _ => Iff.rfl, fun h => ?_⟩
  have e := congrArg (fun b : Base Bool Bool => b.admission.parameters.vocabulary)
    (congrArg Subtype.val ((Base.rows Bool Bool).assemble.symm.injective h))
  change Selection.mk Bool false = Selection.mk Bool true at e
  exact Bool.false_ne_true (eq_of_heq (Selection.mk.inj e).2)

/-- Only the resolution test checks the normalized input. -/
def restricted : Base Bool Bool :=
  let d := (vocabulary true).admission
  { vocabulary true with admission :=
      { d with tests := { d.tests with resolution := fun r x _ => r = x } } }

/-- The selected point normalizes to true, while the other point fails
the resolution test. Both the combined predicate and the primitive tests are checked. -/
theorem resolution_pair :
    restricted.Valid ∧ restricted.extracts false true ∧ ¬ restricted.extracts true true ∧
    restricted.admission.allows true true ∧ ¬ restricted.admission.allows false true := by
  have h : restricted.admission.allows true true := ⟨trivial, trivial, rfl, trivial⟩
  have k : ¬ restricted.admission.allows false true :=
    fun p => Bool.false_ne_true p.2.2.1.symm
  exact ⟨⟨fun _ => iff_of_true trivial ⟨trivial, trivial, rfl, trivial⟩, Set.finite_univ⟩,
    h, k, h, k⟩

end SHIGURE.Reconstruction.Geometry.Examples
