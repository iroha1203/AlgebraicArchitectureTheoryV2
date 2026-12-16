import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual

/-! # The empty family of directions in Theorem 10.6

## Implementation notes

At the base of the induction the charts still form the category C.
Use the empty family of transitions on each chart object. Keeping
the original index type lets this comparison apply directly to an
empty subtype of remaining directions without reindexing to Empty.
-/

noncomputable section
namespace SHIGURE.Transition.Residual
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C]
  {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {r s : ∀ i, C ⥤ E i}
  {J : ∀ i j : I, i ≠ j → Type g} [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j ne, Face (r i) (s i) (r j) (s j) (J i j ne)) [IsEmpty I]

/-- Insert the unique empty transition family at the last stage of Theorem 10.6. -/
def emptyComparison : C ⥤ (valid V W).FullSubcategory where
  obj X := ⟨⟨X, Pi.isoMk fun i => isEmptyElim i⟩,
    fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  map f := ObjectProperty.homMk ⟨f, funext fun i => isEmptyElim i⟩

/-- With no directions left, the comparison retains the given chart object. -/
theorem emptyComparison_obj (X : C) : ((emptyComparison V W).obj X).obj.obj = X := rfl

/-- The empty comparison retains every local map, including noninvertible maps. -/
theorem emptyComparison_map {X Y : C} (f : X ⟶ Y) :
    ((emptyComparison V W).map f).hom.app = f := rfl

/-- Base case of Theorem 10.6. The identity on charts identifies any two
empty transition families on the same object. -/
theorem emptyComparison_equiv : (emptyComparison V W).IsEquivalence where
  faithful := ⟨fun {X Y} _ _ h =>
    congrArg (fun f : (emptyComparison V W).obj X ⟶ (emptyComparison V W).obj Y =>
      f.hom.app) h⟩
  full := ⟨fun {_ _} f => ⟨f.hom.app, rfl⟩⟩
  essSurj := ⟨fun X => by
    refine ⟨X.obj.obj, ⟨ObjectProperty.isoMk _ (isoMk (Iso.refl _) ?_)⟩⟩
    exact funext fun i => isEmptyElim i⟩

end SHIGURE.Transition.Residual
