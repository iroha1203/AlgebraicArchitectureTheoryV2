import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveLaws
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples

/-! # Detecting a changed mixed comparison on two-sort models

For the identity law a single flip changes the image of the first vertex.
For composition both short squares flip the two sorts. The long square
must keep the original model map because the two flips cancel.
-/

namespace SHIGURE.SemanticChanges.RestrictionNerveExamples

open CategoryTheory PrimitiveComparisonExamples PrimitiveGroupoidExamples
open PolynomialRealizations.FixedShared

/-- The original Part I models, with their entire category of maps.
Test for Theorem 7.7 on the original two-sort Part I model. -/
abbrev C := Model theory

/-- The constant functor at the model with full relation and partial domain.
Test for Theorem 7.7 on the original two-sort Part I model. -/
def selectFull : C ⥤ C := (Functor.const C).obj fullModel

/-- The actual simultaneous flip at every object of the domain.
Test for Theorem 7.7 on the original two-sort Part I model. -/
def flipBoth : selectFull ≅ selectFull := (Functor.const C).mapIso swap

/-- Every degree has a chain at which the two choices can be distinguished.
Test for Theorem 7.7 on the original two-sort Part I model. -/
def constantChain (n : ℕ) : ChangeNerveGroupoid C n :=
  ⟨(Functor.const (Fin (n + 1))).obj fullModel⟩

/-- The unchanged mixed comparison preserves the two identity restrictions.
Test for Theorem 7.7 on the original two-sort Part I model. -/
theorem identity (n : ℕ) :
    NerveRestrictId selectFull (P := 𝟭 C) (Q := 𝟭 C) rfl rfl (Iso.refl selectFull) n := by
  apply nerveRestrictId_of_components
  intro X
  rfl

/-- Flipping just the mixed comparison violates the identity restriction law.
Test for Theorem 7.7 on the original two-sort Part I model. -/
theorem not_identity (n : ℕ) :
    ¬ NerveRestrictId selectFull (P := 𝟭 C) (Q := 𝟭 C) rfl rfl flipBoth n := by
  intro h
  unfold NerveRestrictId at h
  have value := congrArg (fun e =>
    ((e.hom.app (constantChain n)).iso.app (0 : Fin (n + 1))).hom.hom.onSort false false) h
  exact Bool.false_ne_true value

/-- Both source restrictions select the full model. The two short mixed
comparisons flip it, and the direct comparison keeps it fixed.
Test for Theorem 7.7 on the original two-sort Part I model. -/
theorem composition (n : ℕ) :
    NerveRestrictComp selectFull selectFull selectFull
      selectFull selectFull (selectFull ⋙ selectFull) (𝟭 C) (𝟭 C) (𝟭 C)
      rfl rfl flipBoth flipBoth (Iso.refl selectFull) n := by
  apply nerveRestrictComp_of_components
  intro X
  apply Model.hom_ext
  intro s x
  cases x <;> rfl

/-- Changing only the direct comparison to a flip disagrees with the two
short comparisons at the first vertex, including in degree zero.
Test for Theorem 7.7 on the original two-sort Part I model. -/
theorem not_composition (n : ℕ) :
    ¬ NerveRestrictComp selectFull selectFull selectFull
      selectFull selectFull (selectFull ⋙ selectFull) (𝟭 C) (𝟭 C) (𝟭 C)
      rfl rfl flipBoth flipBoth flipBoth n := by
  intro h
  unfold NerveRestrictComp at h
  have value := congrArg (fun e =>
    ((e.hom.app (constantChain n)).iso.app (0 : Fin (n + 1))).hom.hom.onSort false false) h
  exact Bool.false_ne_true value.symm

end SHIGURE.SemanticChanges.RestrictionNerveExamples
