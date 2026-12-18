import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTowerLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserveTest

/-! # Finite closure and countable selection on the two-symbol model -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Test

attribute [local instance] familyOrder finiteOrder stageOrder

/-- Each declaration is retained by a two-name finite subcontext. -/
theorem finite_closure : FiniteFragment.HasFiniteClosure withoutLaw := by
  rintro d ⟨i,hi⟩
  have hf : (piece i).declarations.Finite := by
    change Set.Finite ({Declaration.sort (), Declaration.total i} : Set (Declaration presentation))
    exact (Set.finite_singleton _).insert _
  exact ⟨⟨piece i,primitiveCover.subset i,hf⟩,hi⟩

/-- The complete two-symbol stage alone is cofinal. -/
theorem countable :
    ∃ a : ℕ → family.Index, Monotone a ∧ ∀ i, ∃ n, i ≤ a n := by
  apply sequence directed (Set.countable_singleton (α := family.Index) (Set.univ : Set Bool))
  exact fun i => ⟨_,rfl,Set.subset_univ (show Set Bool from i)⟩

/-- Omitting every joint stage fails even for this finite family. -/
theorem singletons :
    ¬ ∀ i : family.Index, ∃ b : Bool, i ≤ (show family.Index from ({b} : Set Bool)) := by
  intro h
  obtain ⟨b,hb⟩ := h (Set.univ : Set Bool)
  change (Set.univ : Set Bool) ⊆ {b} at hb
  have k : (!b) = b := hb (Set.mem_univ _)
  cases b <;> contradiction

end Test

end SHIGURE.Fragments
