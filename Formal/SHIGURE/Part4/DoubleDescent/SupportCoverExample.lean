import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences
import Formal.SHIGURE.Part1.ContextExamples

/-! # A witness referring to both operations in the Chapter 3 presentation -/

namespace SHIGURE.SupportCover.Example
open DeclarationContext Chapter3.OmittedLaw

/-- A recorded Boolean witness for which both unary symbols were read. -/
def both : Set (Declaration presentation) :=
  witness (s := ()) (Γ := []) .truth {.total false, .total true}

/-- The witness is supported by the union of the two primitive contexts. -/
theorem in_union : both ⊆ withoutLaw.declarations := by
  apply Set.union_subset
  · intro d h
    cases d with
    | sort s => cases s; exact sort_covered
    | total b => exact symbol_covered b
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
    | law name =>
      rw [Declaration.formulaSupport_eq, Declaration.sorts_eq_image] at h
      rcases h with ⟨s, _, e⟩ | hf
      · cases e
      · exact (Declaration.law_notMem_formula name _ hf).elim
  · exact Set.insert_subset (symbol_covered false)
      (Set.singleton_subset_iff.mpr (symbol_covered true))

/-- Covering all names is insufficient. The same context covered in
one piece retains the witness, while the primitive cover separates it. -/
theorem contrast :
    Together (DeclarationCover.identity withoutLaw) (fun _ : Unit => both) ∧
    ¬ Together primitiveCover (fun _ : Unit => both) := by
  refine ⟨fun _ => ⟨PUnit.unit, in_union⟩, fun h => ?_⟩
  obtain ⟨i, hi⟩ := h ()
  have l : Declaration.total false ∈ (piece i).declarations := hi (Or.inr (by simp))
  have r : Declaration.total true ∈ (piece i).declarations := hi (Or.inr (by simp))
  cases i <;> simp [piece] at l r

end SHIGURE.SupportCover.Example
