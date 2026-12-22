import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryImage
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryExamples

/-! # Testing the observation functor and its actual image (Corollary 20.17)

## Implementation notes

The integer examples have the same ports and underlying free line.
A change of sign transports the input state and leaves every answer
unchanged. The one-step observation distinguishes the zero endomorphism
from the identity. These are also two test arrays for the same vanishing
Law. The second has the right rank and shift behavior yet is excluded
from the image.
-/

noncomputable section

namespace SHIGURE.MinimalScheme.QueryPath.IntegerTest

open AlgebraicGeometry CategoryTheory Opposite Minimal SchemeDescent RankOneHankel Examples

/-- The input and output sizes and the prescribed rank all equal one. -/
abbrev onePort : Unit → ℕ := fun _ => 1

/-- The designated query input on the actual integer systems. -/
def state := inputState (p := onePort) integerScheme Loop onePort () 0

/-- The designated input commutes with the comparison. Identifying the
two underlying free lines and omitting transport gives a different state. -/
theorem state_test :
    (∃ e : signed ≅ fixed,
      (Query.states (family integerScheme Loop onePort onePort) ()).map e.hom.hom
        (state.val signed.obj) = state.val fixed.obj) ∧
    state.val signed.obj ≠ state.val fixed.obj := by
  obtain ⟨e⟩ := signed_publicTable.2.1
  refine ⟨⟨e, state.property e.hom.hom⟩, ?_⟩
  intro h
  apply signed_publicTable.1
  apply portMatrix_ext
  ext i j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  exact congrArg (fun x => freeModuleSheafSectionsEquiv integerScheme ⊤ 1 x i) h

/-- Equal observations for the two coordinate choices and unequal
observations for the two different loops in the same Law category. -/
theorem answers_test : answers signed = answers fixed ∧ answers fixed ≠ answers killed := by
  have hp : 0 < ∑ s, onePort s := by simp [onePort]
  obtain ⟨e⟩ := signed_publicTable.2.1
  refine ⟨(unique_iso_iff_answers signed fixed hp).mp
    ⟨e, fun g => minimal_iso_unique _ _ _ _⟩, ?_⟩
  intro h
  obtain ⟨e, _⟩ := (unique_iso_iff_answers fixed killed hp).mpr h
  exact killed_publicTable.2.2 ⟨e⟩

/-- The bundled functor of Construction 20.1 sends the change of basis
to an isomorphism. No arrow joins the other pair in its discrete target. -/
theorem observation_test :
    let F := observation projector onePort onePort onePort (𝟙 integerScheme)
    Nonempty (F.obj signed ≅ F.obj fixed) ∧ IsEmpty (F.obj fixed ⟶ F.obj killed) := by
  intro F
  obtain ⟨e⟩ := signed_publicTable.2.1
  exact ⟨⟨F.mapIso e⟩, ⟨fun h => answers_test.2 (Discrete.eq_of_hom h)⟩⟩

/-- The killed system satisfies the written zero Law as well as idempotence. -/
def zeroModel : KilledFamily :=
  ⟨killed.obj, killed.property.1, (satisfiesLinearLaws_iff_sheaf _ _ _).mpr fun _ => rfl,
    killed.property.2.2⟩

/-- For a single fixed Law, a positive and a negative scalar array in
the precise codomain of the observation functor. -/
theorem image_test :
    answers killed ∈ Set.range (answers : KilledFamily → _) ∧
    answers fixed ∉ Set.range (answers : KilledFamily → _) := by
  refine ⟨⟨zeroModel, rfl⟩, ?_⟩
  rintro ⟨C, h⟩
  apply integer_image_test.2
  have hb : wordBound onePort = 0 := by simp [wordBound, onePort]
  change responses C.obj (2 * wordBound onePort + 1) =
    responses fixed.obj (2 * wordBound onePort + 1) at h
  rw [hb] at h
  exact ⟨C, h⟩

/-- The raw input table assembled from an observed answer array. -/
def tableOf (C : Family) :=
  assemble (X := integerScheme) (d := wordBound onePort) (answers C)

/-- The two arrays test the intrinsic validity predicate. For the failing
array the minor and shift certificates are still available. -/
theorem certificate_test :
    (tableOf killed).Valid (n := onePort) (zeroLoopLaw ℤ) (𝟙 integerScheme) ∧
    (tableOf fixed).Minors onePort ∧ (tableOf fixed).Shifts ∧
    ¬ (tableOf fixed).Valid (n := onePort) (zeroLoopLaw ℤ) (𝟙 integerScheme) := by
  have hp : 0 < ∑ s, onePort s := by simp [onePort]
  have ht : tableOf fixed = publicTable fixed.obj (wordBound onePort) := by
    unfold tableOf
    rw [answers_table, assemble_coordinates]
  have hk := publicTable_valid fixed hp
  refine ⟨(mem_image_iff _ hp).mp image_test.1, ht.symm ▸ hk.minors, ht.symm ▸ hk.shifts, ?_⟩
  exact fun h => image_test.2 ((mem_image_iff _ hp).mpr h)

/-- Reconstruction actually produces a model with the first array and
a unique comparison to the given zero model. It cannot produce the second. -/
theorem restoration_test :
    ∃ C : KilledFamily, answers C = answers killed ∧ answers C ≠ answers fixed ∧
      ∃ e : C ≅ zeroModel, ∀ f : C ≅ zeroModel, f = e := by
  have hp : 0 < ∑ s, onePort s := by simp [onePort]
  let C : KilledFamily := restore (answers killed) hp certificate_test.1
  have h : answers C = answers killed := answers_restore _ hp certificate_test.1
  exact ⟨C, h, fun e => image_test.2 ⟨C, e⟩,
    (unique_iso_iff_answers C zeroModel hp).mpr h⟩

end SHIGURE.MinimalScheme.QueryPath.IntegerTest
