import Formal.SHIGURE.Part3.SemanticChanges.NativeOriginalAlgebra

/-!
# Native tests of the same Boolean span

The graph atom in the Set interpretation tests the domain leg and the value
leg of the same span. For two identity legs, the same input accepts its own
value and rejects the other Boolean value.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

/-- The identity span has a witness for `(true, true)`. Its two legs would
force any witness for `(true, false)` to be both Boolean values. -/
theorem nativeSpan_identity_selects_value :
    let span : AmbientPartial Bool Bool := ⟨MonoOver.mk (𝟙 Bool), 𝟙 Bool⟩
    nativeSpan span true true ∧ ¬ nativeSpan span true false := by
  dsimp only
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  rintro ⟨a, ha, hb⟩
  have input : a = true := ha
  have value : a = false := hb
  exact Bool.noConfusion (input.symm.trans value)

end SHIGURE.SemanticChanges.NativeCartesian
