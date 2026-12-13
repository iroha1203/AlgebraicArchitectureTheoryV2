import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples

/-! # Noninvertible model edges and specified Segal gluing

A constant, noninjective edge is followed by an identity edge. Changing only
the specified intermediate gluing changes the long composite. Independently
valid edge comparisons need not satisfy the comparison's gluing condition.
-/

namespace SHIGURE.SemanticChanges.ChangeNerveExamples

open CategoryTheory PrimitiveComparisonExamples PrimitiveGroupoidExamples

/-- The example uses the actual Part I category of the two-sort theory. -/
abbrev C := Model theory

/-- The first edge is a genuine noninjective model arrow. -/
def first : ChangeGroupoid C := change C (modelMap (fun _ => false))

/-- Theorem 7.7 example. Follow the constant change by the identity of its target to isolate the
effect of changing the gluing isomorphism. -/
def tail : ChangeNerveGroupoid C 1 := ⟨ComposableArrows.mk₁ (𝟙 fullModel)⟩

/-- Equation (7.2) example. The first target already equals the next source, so reflexive gluing
gives a reference pair for comparison. -/
def plain : ChangeNervePair C 0 := ⟨first, tail, Iso.refl _⟩

/-- The same edges may carry a different specified intermediate identification. -/
def twisted : ChangeNervePair C 0 := ⟨first, tail, Core.isoMk swap⟩

/-- The change itself is not required invertible or injective. -/
theorem first_not_injective : ¬ Function.Injective (first.of.hom.hom.onSort false) := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

/-- The ordinary composable chain has constant-false long edge. -/
theorem plain_long_value :
    (changeNerveEdge (changeNerveGlueObj C plain) 0 2 (by decide)).hom.onSort false false =
      false := rfl

/-- The nonidentity gluing is inserted into the actual semantic composite. -/
theorem twisted_long_value :
    (changeNerveEdge (changeNerveGlueObj C twisted) 0 2 (by decide)).hom.onSort false false =
      true := rfl

/-- A nonidentity source comparison preserves the first constant edge. -/
def firstComparison : first ⟶ first :=
  ⟨Arrow.isoMk swap (Iso.refl _) (by apply Model.hom_ext; intro s x; rfl)⟩

/-- An invertible comparison of the tail acts by flip at both endpoints. -/
def tailComparison : tail ⟶ tail :=
  ⟨ComposableArrows.isoMk₁ swap swap (by
    change (𝟙 fullModel) ≫ swap.hom = swap.hom ≫ 𝟙 fullModel
    simp only [Category.id_comp, Category.comp_id])⟩

/-- Positive instance: compatible edge comparisons give an actual two-fiber arrow. -/
def compatibleComparison : plain ⟶ plain where
  fst := firstComparison
  snd := 𝟙 tail
  w := rfl

/-- Negative instance: valid squares on both edges can fail the independent gluing condition. -/
theorem tail_flip_breaks_gluing :
    ¬ (target C).map firstComparison ≫ plain.iso.hom =
      plain.iso.hom ≫ (changeNerveSource C 1).map tailComparison := by
  intro h
  have point := congrArg (fun f => f.iso.hom.hom.onSort false false) h
  exact Bool.false_ne_true point

end SHIGURE.SemanticChanges.ChangeNerveExamples
