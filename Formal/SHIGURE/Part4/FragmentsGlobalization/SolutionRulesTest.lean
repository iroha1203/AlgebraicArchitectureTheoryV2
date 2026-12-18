import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRules
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRulesNegative

/-! # Object and arrow tests on a constant diagram in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Chapter3.OmittedLaw Fragments.Test

namespace Test

/-- Keep the prescribed object tests without fixing any arrow. -/
def objects : Tests presentation where
  obj := Example.prescribed.obj
  map _ _ _ _ := True

/-- Keep the same joint object constraint and allow the identity. -/
def relaxed : Fragments.Rules.{0,0} presentation where
  Index := Unit
  support _ := withoutLaw
  obj _ A := A = constantsModel
  map _ _ _ _ := True

/-- The diagram passes the object tests but its identity fails the
unrelaxed joint arrow test. -/
theorem contrast :
    let L : Cat.{0,1} := Cat.of (Native withoutLaw)
    let F : L ⥤ Native withoutLaw := (CategoryTheory.Functor.const L).obj constantsModel
    satisfies objects relaxed F ∧ ¬ satisfies objects joint F := by
  dsimp only
  obtain ⟨ha,_,_,_⟩ := @Example.contrast without_law_le_whole
  refine ⟨⟨fun _ => ⟨ha,passes.1⟩,fun _ _ _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩,?_⟩
  intro h
  exact fails.2 (h.2 (𝟙 constantsModel)).2

end Test

end SHIGURE.Solutions
