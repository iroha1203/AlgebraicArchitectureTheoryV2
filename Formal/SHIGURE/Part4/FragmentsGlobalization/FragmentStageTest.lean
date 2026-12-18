import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStages
import Formal.SHIGURE.Part1.ContextExamples

/-! # Common upper stages in Setting 13.1 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Test

/-- A fragment for each subset of the two operation declarations,
including the joint fragment and the empty subset. -/
def family : DeclarationCover withoutLaw where
  Index := Set Bool
  piece s := union fun i : {i // i ∈ s} => piece i
  subset := fun _ => union_le fun i => primitiveCover.subset i.val
  covers := by
    rintro d ⟨i,hi⟩
    exact ⟨{i},⟨i,rfl⟩,hi⟩

/-- The inherited subset order orients the larger-to-smaller reducts. -/
def familyOrder : PartialOrder family.Index :=
  inferInstanceAs (PartialOrder (Set Bool))

attribute [local instance] familyOrder

/-- Common upper stages are built by taking unions of the retained names. -/
theorem directed : Filtered family where
  inhabited := ⟨(∅ : Set Bool)⟩
  mono := by
    intro a b h d
    rintro ⟨i,hi⟩
    exact ⟨⟨i.val,h i.property⟩,hi⟩
  later := fun i j => ⟨(fun a b : Set Bool => a ∪ b) i j,Set.subset_union_left, Set.subset_union_right⟩

/-- No order can make just the two separate pieces into a filtered
cover. A later piece would need to contain both operation symbols. -/
theorem separate [Preorder primitiveCover.Index] : ¬ Filtered primitiveCover := by
  intro h
  obtain ⟨b,l,r⟩ := h.later false true
  have a := h.mono l (show Declaration.total false ∈ (piece false).declarations from Or.inr rfl)
  have c := h.mono r (show Declaration.total true ∈ (piece true).declarations from Or.inr rfl)
  change Declaration.total false ∈ (piece b).declarations at a
  change Declaration.total true ∈ (piece b).declarations at c
  simp [piece] at a c
  exact Bool.false_ne_true (a.trans c.symm)

end Test

end SHIGURE.Fragments
