import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # All primitive sheaf polynomial changes and their comparisons

The independent vertices use the degree-free original model category.
Its primitive Hom already contains the actual sheaf maps and the all-test
operation and quantity equations. Reindexing by the allowed theory functor
keeps the original theory arrow, including for a supported chosen context.
-/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.TotalComparisons

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.SemanticChanges

variable {J : Type j} [Category.{h} J]

/-- The existing polynomial model row reindexed by the permitted theory arrows. -/
private abbrev models (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) :
    Jᵒᵖ ⥤ Cat.{u,u+1} :=
  (LocallyFreePolynomialModels.schemeRows.reindex E.op).row (op X)

/-- The actual variable-theory polynomial total, including every original model and map. -/
private abbrev semantics (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) :
    TheorySemantics.{j,h,u+1,u} J :=
  (models E X).toPseudoFunctor'

/-- The independent endpoints, quotient translation and raw preserving sheaf maps.
The original native Hom is given by its carrier family and primitive equations. -/
structure MixedChange (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) where
  source : J
  target : J
  translation : source ⟶ target
  sourceModel : LocallyFreePolynomialModels X (E.obj source).obj
  targetModel : LocallyFreePolynomialModels X (E.obj target).obj
  state : LocallyFreePolynomialModels.Hom sourceModel
    (((models E X).map translation.op).toFunctor.obj targetModel)

namespace MixedChange

variable {E : J ⥤ PolynomialTheory.{u}} {X : Scheme.{u}}

/-- Evaluate in the actual total category without changing either endpoint or the original H. -/
def toArrow (A : MixedChange E X) : Arrow (TotalCategory (semantics E X)) :=
  Arrow.mk (show (⟨A.source, A.sourceModel⟩ : TotalCategory (semantics E X)) ⟶
    ⟨A.target, A.targetModel⟩ from ⟨A.translation, A.state⟩)

/-- Recover every native arrow's independent endpoint and primitive data. -/
def ofArrow (A : Arrow (TotalCategory (semantics E X))) : MixedChange E X :=
  ⟨A.left.base, A.right.base, A.hom.base, A.left.fiber, A.right.fiber, A.hom.fiber⟩

/-- Evaluation has the original sheaf map at each source sort. -/
theorem toArrow_onSort (A : MixedChange E X) (s : (E.obj A.source).obj.signature.SortType) :
    A.toArrow.hom.fiber.onSort s = A.state.onSort s := rfl

end MixedChange

/-- The independent polynomial change objects read the original change groupoid. -/
private def mixedObjectEquiv (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) :
    MixedChange E X ≃ ChangeGroupoid (TotalCategory (semantics E X)) where
  toFun A := ⟨A.toArrow⟩
  invFun A := MixedChange.ofArrow A.of
  left_inv A := by cases A; rfl
  right_inv A := by
    rcases A with ⟨⟨⟨i, M⟩, ⟨t, N⟩, ⟨f, H⟩⟩⟩
    rfl

/-- The same independent polynomial data and all isomorphisms between its changes. -/
abbrev MixedGroupoid (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) :=
  InducedCategory (ChangeGroupoid (TotalCategory (semantics E X))) (mixedObjectEquiv E X)

/-- Theorem 7.6 on the whole polynomial mode, reusing the actual change category. -/
def mixedEquivalence (E : J ⥤ PolynomialTheory.{u}) (X : Scheme.{u}) :
    MixedGroupoid E X ≌ ChangeGroupoid (TotalCategory (semantics E X)) :=
  Equivalence.induced (mixedObjectEquiv E X)

/-- Every independent α, β and pair of polynomial state isomorphisms satisfying
the original base and κ squares occurs exactly once as a comparison. -/
def mixedComparisonEquiv {E : J ⥤ PolynomialTheory.{u}} {X : Scheme.{u}}
    (A B : MixedGroupoid E X) :
    TotalComparison (semantics E X) A.toArrow.hom B.toArrow.hom ≃ (A ⟶ B) :=
  (totalComparisonChangeHomEquiv (semantics E X) A.toArrow.hom B.toArrow.hom).trans
    (InducedCategory.homEquiv
      (D := ChangeGroupoid (TotalCategory (semantics E X)))
      (F := mixedObjectEquiv E X) (X := A) (Y := B)).symm

end SHIGURE.PolynomialRealizations.TotalComparisons
