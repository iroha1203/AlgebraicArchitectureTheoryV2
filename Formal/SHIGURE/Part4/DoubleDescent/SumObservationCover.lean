import Formal.SHIGURE.Part4.DoubleDescent.SumObservationNative

/-! # The two declaration covers in Example 10.9

## Implementation notes

Track the two input sorts separately from the full support of the named
quantity. The former still belong to the union after dropping the observation,
so they detect the separation of the variables on that smaller context.
Lift the two Boolean indices to the universe of the presentation as required
by `DeclarationCover`.
-/

namespace SHIGURE.SumObservation
open DeclarationContext SupportCover
universe u

/-- The references to the variables occurring in the addition of Example 10.9. -/
def inputSupport : Set (Declaration presentation.{u}) :=
  {.sort Name.x, .sort Name.y}

/-- The observation also needs the binary quantity and its output sort. -/
def jointSupport : Set (Declaration presentation.{u}) :=
  insert (.quantity PUnit.unit) (insert (.sort Name.t) inputSupport)

variable {U : DeclarationContext presentation.{u}}

/-- The arity in Example 10.9 forces every patch retaining the quantity
to retain its two arguments and its target. -/
theorem sorts_of_quantity (kept : Declaration.quantity PUnit.unit ∈ U.declarations) :
    Declaration.sort Name.x ∈ U.declarations ∧
    Declaration.sort Name.y ∈ U.declarations ∧
    Declaration.sort Name.t ∈ U.declarations := by
  have deps := U.closed kept
  change Declaration.sorts (P := presentation) [Name.t, Name.x, Name.y] ⊆ U.declarations at deps
  exact ⟨deps (Declaration.sort_mem_sorts (by simp)),
    deps (Declaration.sort_mem_sorts (by simp)),
    deps (Declaration.sort_mem_sorts List.mem_cons_self)⟩

/-- A common patch for the arguments is precisely the support test
for the two positions of the binary observation. -/
theorem together_inputs_iff (cover : DeclarationCover U) :
    Together cover (fun _ : Unit => inputSupport) ↔
      ∃ i, Declaration.sort Name.x ∈ (cover.piece i).declarations ∧
        Declaration.sort Name.y ∈ (cover.piece i).declarations := by
  simp only [Together, inputSupport, Set.insert_subset_iff, Set.singleton_subset_iff, forall_const]

/-- Every declaration cover in Example 10.9 carries the entire observation
on one patch exactly when the context retains the named quantity. -/
theorem together_joint_iff (cover : DeclarationCover U) :
    Together cover (fun _ : Unit => jointSupport) ↔
      Declaration.quantity PUnit.unit ∈ U.declarations := by
  constructor
  · intro h
    exact Together.ambient cover h () (Set.mem_insert _ _)
  · intro kept _
    obtain ⟨i, hi⟩ := cover.covers kept
    obtain ⟨hx, hy, ht⟩ := sorts_of_quantity hi
    exact ⟨i, Set.insert_subset hi (Set.insert_subset ht
      (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)))⟩

/-- The quantity in Example 10.9 prevents separation of the two variables. -/
theorem together_inputs_of_quantity (cover : DeclarationCover U)
    (kept : Declaration.quantity PUnit.unit ∈ U.declarations) :
    Together cover (fun _ : Unit => inputSupport) := by
  intro _
  obtain ⟨i, hi⟩ := (together_joint_iff cover).mpr kept ()
  exact ⟨i, fun _ h => hi (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))⟩

/-- Each piece in the split of Example 10.9 retains a single variable. -/
def splitPiece (i : ULift.{u} Bool) : DeclarationContext presentation.{u} where
  declarations := {Declaration.sort (if i.down then Name.y else Name.x)}
  closed kept := by
    rw [Set.mem_singleton_iff] at kept
    cases kept
    rw [Declaration.sort_dependencies]
    exact Set.empty_subset _

/-- The context obtained by discarding the named observation in Example 10.9. -/
def inputsOnly : DeclarationContext presentation.{u} := union splitPiece

/-- The two singleton pieces cover the context of the input variables. -/
def splitCover : DeclarationCover inputsOnly.{u} where
  Index := ULift.{u} Bool
  piece := splitPiece
  subset := le_union splitPiece
  covers := fun h => h

/-- Both inputs of Example 10.9 survive in the union of the pieces. -/
theorem inputs_in_union : inputSupport.{u} ⊆ inputsOnly.declarations :=
  Set.insert_subset ⟨⟨false⟩, rfl⟩ (Set.singleton_subset_iff.mpr ⟨⟨true⟩, rfl⟩)

/-- The split fails the common support test even for the two inputs alone. -/
theorem not_together_split :
    ¬ Together splitCover.{u} (fun _ : Unit => inputSupport) := by
  intro h
  obtain ⟨i, hx, hy⟩ := (together_inputs_iff _).mp h
  change Declaration.sort Name.x ∈ (splitPiece i).declarations at hx
  change Declaration.sort Name.y ∈ (splitPiece i).declarations at hy
  simp only [splitPiece, Set.mem_singleton_iff] at hx hy
  have eq : Name.x.{u} = Name.y := Declaration.sort.inj (hx.trans hy.symm)
  cases eq

/-- The split cover cannot cover a context retaining the observation. -/
theorem quantity_omitted :
    Declaration.quantity PUnit.unit ∉ inputsOnly.{u}.declarations :=
  fun kept => not_together_split (together_inputs_of_quantity splitCover kept)

end SHIGURE.SumObservation
