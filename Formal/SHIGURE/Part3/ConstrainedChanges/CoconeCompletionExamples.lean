import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion

/-! # Singleton-fixed squares in Example 8.13

A point of the apex determines both legs of a commuting square over two
singleton identities. Choosing distinct Boolean points violates the square equation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

/-- An actual pointed set supplies the singleton-fixed square in Example 8.13. -/
def singletonSquareCocone (Z : Type u) (z : Z) :
    PushoutCocone (𝟙 (PUnit.{u+1}) : PUnit.{u+1} ⟶ PUnit.{u+1})
      (𝟙 (PUnit.{u+1}) : PUnit.{u+1} ⟶ PUnit.{u+1}) :=
  PushoutCocone.mk (fun _ => z) (fun _ => z) rfl

/-- Every set and chosen point gives a genuine non-strict fixed-diagram completion. -/
def singletonSquareCompletion (Z : Type u) (z : Z) :
    FixedSquareCompletion (𝟙 (PUnit.{u+1}) : PUnit.{u+1} ⟶ PUnit.{u+1})
      (𝟙 (PUnit.{u+1}) : PUnit.{u+1} ⟶ PUnit.{u+1}) :=
  pushoutCoconeCompletion _ _ (singletonSquareCocone Z z)

/-- Distinct proposed points fail the actual commutative-square equation. -/
theorem singleton_square_distinct_points_do_not_commute :
    (𝟙 PUnit : PUnit ⟶ PUnit) ≫ (fun _ => false : PUnit ⟶ Bool) ≠
      (𝟙 PUnit : PUnit ⟶ PUnit) ≫ (fun _ => true : PUnit ⟶ Bool) := by
  intro h
  have e := congrFun h PUnit.unit
  cases e

end SHIGURE.ConstrainedChanges
