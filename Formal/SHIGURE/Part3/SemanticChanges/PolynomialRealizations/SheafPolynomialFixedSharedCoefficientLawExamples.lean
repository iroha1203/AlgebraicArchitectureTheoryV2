import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples
import Mathlib.CategoryTheory.Category.Preorder

/-! # Testing coefficient coherence with a nonidentity comparison

The nonidentity map of the two-element base acts by the constant functor
at the original two-sort model. Flipping both sorts is a valid natural
isomorphism of this functor. Inserting it into the binary comparisons can
break the triangles and the associativity equation of Theorem 7.7.
-/

namespace SHIGURE.SemanticChanges.CoefficientLawExamples

open CategoryTheory PrimitiveComparisonExamples PrimitiveGroupoidExamples

/-- Both base objects carry the same original model category.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
abbrev models (_ : Bool) := Model theory

/-- An arrow between distinct base objects selects the full model.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
def act {i j : Bool} (_ : j ⟶ i) : models i ⥤ models j :=
  if i = j then 𝟭 _ else (Functor.const _).obj fullModel

/-- The genuine identity comparison.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
def un (i : Bool) : act (𝟙 i) ≅ 𝟭 _ := eqToIso (by simp only [act, if_true])

/-- The unchanged and flipped choices are both invertible at every vertex.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
def comparison (flip : Bool) {i j k : Bool} (a : j ⟶ i) (b : k ⟶ j) :
    act a ⋙ act b ≅ act (b ≫ a) := by
  let e := if flip then swap else Iso.refl fullModel
  cases i <;> cases j <;> cases k
  all_goals first
    | exact (Functor.const (Model theory)).mapIso e
    | exact Iso.refl _
    | exact False.elim ((show ¬ true ≤ false by decide) (leOfHom a))
    | exact False.elim ((show ¬ true ≤ false by decide) (leOfHom b))

/-- The only nonidentity arrow of the base.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
abbrev step : false ⟶ true := homOfLE (by decide)

/-- The original two-stage comparison satisfies both unit equations.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
theorem units :
    CoeffLeft models (@act) un (@comparison false) step fullModel ∧
    CoeffRight models (@act) un (@comparison false) step fullModel := by
  constructor <;> rfl

/-- The unchanged comparisons give the same three-stage map.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
theorem associative :
    CoeffAssoc models (@act) (@comparison false) (𝟙 true) (𝟙 true) step fullModel := by
  rfl

/-- The first identity now inserts the actual nontrivial model comparison.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
theorem not_left :
    ¬ CoeffLeft models (@act) un (@comparison true) step fullModel := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : fullModel ⟶ fullModel => f.hom.onSort false false) h.symm)

/-- The second identity has the same obstruction on the full model.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
theorem not_right :
    ¬ CoeffRight models (@act) un (@comparison true) step fullModel := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : fullModel ⟶ fullModel => f.hom.onSort false false) h.symm)

/-- The two routes apply the flip once and twice, respectively.
Test of the coefficient laws of Theorem 7.7 using the two-sort Part I model. -/
theorem not_associative :
    ¬ CoeffAssoc models (@act) (@comparison true) (𝟙 true) (𝟙 true) step fullModel := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : fullModel ⟶ fullModel => f.hom.onSort false false) h.symm)

end SHIGURE.SemanticChanges.CoefficientLawExamples
