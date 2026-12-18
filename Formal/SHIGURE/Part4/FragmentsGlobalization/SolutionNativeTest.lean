import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRealize
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCollapseTest

/-! # Recovery of a native model category in Theorem 13.3

## Implementation notes

Each stage has one prescribed reading, the reduct of the whole model
category to that stage. Taking the model category itself as the source
lets this singleton diagram test recovery of noninvertible maps as well
as objects.
-/

noncomputable section
namespace SHIGURE.Solutions.Test
open CategoryTheory DeclarationContext StrictMatching Opposite Chapter3.OmittedLaw
open Fragments.Test

attribute [local instance] familyOrder

/-- Singleton solution sets on the directed cover of the two unary symbols. -/
def singletons : family.Indexᵒᵖ ⥤ Type := (CategoryTheory.Functor.const _).obj Unit

/-- The prescribed readings commute with each inclusion by strict
composition of the native restriction functors. -/
def reducts : Readings directed singletons (Cat.of (Native withoutLaw)) where
  read i _ := Selected.modelRestriction (family.subset i)
  cut {_i j} a _ := Selected.modelRestriction_comp (family.subset j) (directed.mono a)

/-- In Theorem 13.3 the section supplied by finite existence has exactly
one realization, the identity on the entire native category. -/
theorem realization_iff_id :
    ∃ a : singletons.sections, ∀ F : Native withoutLaw ⥤ Native withoutLaw,
      (∀ i, F ⋙ Selected.modelRestriction (family.subset i) =
        reducts.read i (a.val (op i))) ↔ F = 𝟭 (Native withoutLaw) := by
  haveI : ∀ i, Nonempty (singletons.obj i) := fun _ => ⟨()⟩
  haveI : ∀ i, Finite (singletons.obj i) := fun _ => inferInstanceAs (Finite Unit)
  obtain ⟨a,F,_,uniq⟩ := reducts.realization
  have e : 𝟭 (Native withoutLaw) = F := uniq (𝟭 (Native withoutLaw)) (fun _ => rfl)
  refine ⟨a, fun G => ⟨fun h => (uniq G h).trans e.symm, ?_⟩⟩
  rintro rfl i
  rfl

/-- The recovered functor of Theorem 13.3 retains the noninvertible
collapse detected by the comparison of Theorem 13.2. -/
theorem recovered_collapse :
    ∃ a : singletons.sections, reducts.global a = 𝟭 (Native withoutLaw) ∧
      ¬ IsIso ((reducts.global a).map close) := by
  obtain ⟨a,h⟩ := realization_iff_id
  have e := (h (reducts.global a)).mp (reducts.global_at a)
  refine ⟨a,e,?_⟩
  rw [e, CategoryTheory.Functor.id_map]
  intro hi
  apply survives
  infer_instance

end SHIGURE.Solutions.Test
