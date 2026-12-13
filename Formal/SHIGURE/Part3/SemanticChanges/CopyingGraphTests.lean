import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples

/-! # The functional graph distinguishes outputs on one actual Zariski test

API examples for the total graph in Construction 7.5.
The two Boolean sections test the output of the primitive operation
without changing its inputs.

## Implementation notes

The two constant Boolean sections on Spec ℤ differ. At a fixed input,
totality gives one graph value and uniqueness excludes a different section.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.CopyingPrimitiveExamples

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
open PrimitiveComparisonExamples

/-- Fixture for Construction 7.5 (the total graph).
A fixed two-coordinate input in the native copying model on Spec ℤ. -/
private def graphInput : Assignment (fun _ : Bool => LocallyConstant base Bool) [false, false] :=
  Assignment.cons (nativeState base (Over.mk (𝟙 base)) false)
    (Assignment.cons (nativeState base (Over.mk (𝟙 base)) true) Assignment.empty)

/-- API example for Construction 7.5 (the total graph).
On this one input the translated total graph accepts one section and
rejects another on the very same test scheme. -/
theorem total_graph_distinguishes_outputs :
    ∃ y z : LocallyConstant base Bool,
      CopyingTheory.Graph (Interpretation.identity theory) (endpoint true true) (.total ())
        (op (Over.mk (𝟙 base))) graphInput y ∧
      ¬ CopyingTheory.Graph (Interpretation.identity theory) (endpoint true true) (.total ())
        (op (Over.mk (𝟙 base))) graphInput z := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  obtain ⟨y, hy, unique⟩ := CopyingTheory.total_graph (Interpretation.identity theory)
    (endpoint true true) () (op (Over.mk (𝟙 base))) graphInput
  have other : ∃ z : LocallyConstant base Bool, z ≠ y := by
    by_cases h : nativeState base (Over.mk (𝟙 base)) false = y
    · refine ⟨nativeState base (Over.mk (𝟙 base)) true, fun e => ?_⟩
      have bad := congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance))
        (h.trans e.symm)
      exact Bool.false_ne_true bad
    · exact ⟨nativeState base (Over.mk (𝟙 base)) false, h⟩
  obtain ⟨z, hz⟩ := other
  exact ⟨y, z, hy, fun h => hz (unique z h)⟩

end SHIGURE.SemanticChanges.CopyingPrimitiveExamples
