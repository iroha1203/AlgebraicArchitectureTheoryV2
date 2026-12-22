import Formal.SHIGURE.Part3.ConstrainedChanges.RuleWordMeaningExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxTransport

/-! # Testing the word tables against actual integer meanings (Setting 22.4)

## Implementation notes

The degree-one and degree-zero choices give coherent words with the
same generator transport. Keep the record action fixed at degree one.
The separate test of meanings in the last block must reject the second
choice, even though both systems of words obey the triangle equations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.WordExamples

open CategoryTheory ConstrainedChanges ConstrainedChanges.Examples.IntegerWords

/-- The admissibility part of the extension checks all types and comparisons. -/
theorem all_allowed : RuleAdmissibility transport allowed where
  invariant _ := by intro x y f; exact Iff.rfl
  transport _ _ _ _ := Set.mem_univ _

/-- Compare the two sets of actual entries after assembling their unit and
composite words. The same semantic transport is used in both tests. -/
theorem meanings_check :
    let R := SyntaxWords.rows transport
    let seen := fun s => R.assemble (R.assemble.symm (words s))
    (RuleAdmissibility transport allowed ∧ RuleWordMeanings (seen twist) (records twist)) ∧
      ¬ (RuleAdmissibility transport allowed ∧ RuleWordMeanings (seen 1) (records twist)) := by
  dsimp only
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨⟨all_allowed, meanings twist⟩, fun h => untwisted_words_no_twisted_meanings ⟨h.2⟩⟩

/-- Each labelled edge evaluates to its own degree on the original graph. -/
private theorem labelled_edge (x y : FreeRuleGroupoid graph) (s : Label) :
    degree (edge x y s) = s := by
  rw [← evaluation_eq_degree]
  exact free_lift_map_generator graph.prefunctor (x := x.as) (y := y.as) s

/-- The dependent extension restores each word as an actual arrow in the
free groupoid, and the degrees of the two selected edges are opposite. -/
theorem selected_words :
    let P := fun _ : Base => presentation
    let R := SyntaxTransport.rows P (records twist)
    let D : SyntaxTransport.Extension P (records twist) :=
      ⟨transport, words twist, all_allowed, meanings twist⟩
    let y := R.assemble (R.assemble.symm D)
    let a := Discrete.mk ()
    degree (y.2.val.unit a vertex) = twist ∧
      degree (y.2.val.comp (𝟙 a) (𝟙 a) vertex) = twist⁻¹ := by
  intro P R D y a
  have h : y = D := R.assemble.apply_symm_apply D
  rw [h]
  exact ⟨labelled_edge _ _ _, labelled_edge _ _ _⟩

end SHIGURE.Reconstruction.Relative.WordExamples
