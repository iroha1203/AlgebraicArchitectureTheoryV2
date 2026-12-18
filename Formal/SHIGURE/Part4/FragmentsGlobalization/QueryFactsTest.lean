import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFacts
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryPair

/-! # Domain evidence is positive data in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z


namespace Test

/-- Ask whether the argument satisfies the primitive domain condition. -/
def definedAt : Formula sig [()] :=
  .atom (.domain () (fun x => x))

/-- The very same existential sentence can hold despite an absent
entry at one tuple. A test of the domain on that tuple distinguishes them. -/
theorem witness :
    verified (all (read (model true))) definedAt (.cons true .empty) ∧
    ¬ verified (all (read (model false))) definedAt (.cons true .empty) ∧
    verified (all (read (model false))) (.ex definedAt) .empty := by
  refine ⟨⟨true,?_⟩,?_,⟨false,false,?_⟩⟩
  · apply Part.eq_some_iff.mpr
    exact ⟨rfl,rfl⟩
  · rintro ⟨y,h⟩
    obtain ⟨a,_⟩ := Part.eq_some_iff.mp h
    exact Bool.false_ne_true (Eq.symm a)
  · apply Part.eq_some_iff.mpr
    exact ⟨rfl,rfl⟩

/-- An explicit negative domain answer is present in the singleton
record. The empty record gives no answer on the same input. -/
theorem supplied_contrast :
    let a : Sheet Answer ({probe} : Set (Input (sig := sig) (model true).carrier)) :=
      fun k _ => read (model false) k
    let b : Sheet Answer (∅ : Set (Input (sig := sig) (model true).carrier)) :=
      fun k _ => read (model false) k
    supplied a probe (Part.none : Part Bool) ∧
      ¬ ∃ y, supplied b probe y := by
  dsimp only
  refine ⟨⟨rfl,contrast.2.2⟩,?_⟩
  rintro ⟨_,h,_⟩
  exact h

end Test

end SHIGURE.Queries
