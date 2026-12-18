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

end Test

end SHIGURE.Queries
