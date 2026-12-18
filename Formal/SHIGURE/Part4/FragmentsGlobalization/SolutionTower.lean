import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionSteps

/-! # The limit of a countable surjective tower in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits Opposite
variable (F : ℕᵒᵖ ⥤ Type v)

/-- Arbitrary prescribed initial solutions can be extended compatibly. -/
theorem tower_section (onto : ∀ n, Function.Surjective (step F n)) (x : F.obj (op 0)) :
    ∃ a : F.sections, a.val (op 0) = x := by
  obtain ⟨a,e,h⟩ := choose_chain F onto x
  refine ⟨⟨fun j => a j.unop,?_⟩,e⟩
  intro i j f
  rw [show f = (homOfLE (leOfHom f.unop)).op from Subsingleton.elim _ _]
  exact descend F h _

/-- The conclusion holds in the actual Type limit with its projections. -/
theorem tower_onto (onto : ∀ n, Function.Surjective (step F n)) :
    Function.Surjective (limit.π F (op 0)) := by
  intro x
  obtain ⟨a,e⟩ := tower_section F onto x
  exact ⟨_,(Types.limitEquivSections_symm_apply F a (op 0)).trans e⟩

/-- No stage finiteness is used. The first set alone needs an element
once all the transitions are assumed surjective. -/
theorem tower_nonempty [h : Nonempty (F.obj (op 0))]
    (onto : ∀ n, Function.Surjective (step F n)) : Nonempty (limit F) := by
  obtain ⟨x⟩ := h
  obtain ⟨a,_⟩ := tower_onto F onto x
  exact ⟨a⟩

end SHIGURE.Solutions
