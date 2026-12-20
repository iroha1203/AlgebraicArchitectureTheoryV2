import Formal.SHIGURE.Part6.ObservationSufficiency.Pointed
import Mathlib.CategoryTheory.Subfunctor.Image

/-! # The actual image of the generated query under coefficient change

## Implementation notes

A coefficient ring i has a set X(i) of inputs. A change of coefficients f
gives an arrow over f from x to X(f)(x) in the category of elements.
On that category the input sections for words, terms, Laws and forgotten
marks give the individual components. Evaluating their product at (i,x)
constructs a natural transformation on the base. Its image is mathlib's
range subfunctor, so no lifts of unrealizable readings are chosen.
-/

open CategoryTheory
universe u v w
namespace SHIGURE.Query

variable {R : Type v} [Category.{w} R] (X : R ⥤ Type u)

/-- The transformation determined by a value section on all inputs,
using the canonical arrow over each coefficient change. -/
@[simps]
def fromInputs {B : R ⥤ Type u} (s : (CategoryOfElements.π X ⋙ B).sections) :
    X ⟶ B where
  app i x := s.val ⟨i, x⟩
  naturality i j f := by
    funext x
    exact (s.property (CategoryOfElements.homMk
      (X.elementsMk i x) (X.elementsMk j (X.map f x)) f rfl)).symm

variable {J : Type u} (V : J → R ⥤ Type u)
  (q : ∀ j, (CategoryOfElements.π X ⋙ V j).sections)

/-- Proposition 20.2. Bundle the sections produced by the primitive
readings and pass to a transformation on the coefficient category. -/
def generated : X ⟶ valueProduct V :=
  fromInputs X (B := valueProduct V)
    (bundleMoving (fun j => CategoryOfElements.π X ⋙ V j) q)

/-- Each component of the generated observation is its original
reading on the indicated input. -/
@[simp]
theorem generated_apply (i : R) (x : X.obj i) (j : J) :
    (generated X V q).app i x j = (q j).val (X.elementsMk i x) := rfl

/-- Naturality with the actual image as target. The value over a
coefficient change is the reading at the transported realization. -/
theorem image_map {i k : R} (f : i ⟶ k) (x : X.obj i) (j : J) :
    (((Subfunctor.range (generated X V q)).toFunctor.map f
      ((Subfunctor.toRange (generated X V q)).app i x)).val j) =
      (q j).val (X.elementsMk k (X.map f x)) := by
  rw [← FunctorToTypes.naturality _ _ (Subfunctor.toRange (generated X V q)) f x]
  rfl

/-- Inclusion of the realizable values after the range-valued query
recovers the product query as a natural transformation. -/
theorem image_factor :
    Subfunctor.toRange (generated X V q) ≫ (Subfunctor.range (generated X V q)).ι =
      generated X V q :=
  Subfunctor.toRange_ι _

/-- Only realizable values are kept, including over empty input sets. -/
theorem toValueImage_surjective (i : R) :
    Function.Surjective ((Subfunctor.toRange (generated X V q)).app i) := by
  rintro ⟨b, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Apply the range construction to the original marked words. Each new
coordinate can be evaluated at any allowed tuple of the new realization,
even one that does not lift to a mark before the coefficient change. -/
theorem marked_image_map {σ : Signature.{u}} (A : X.Elements ⥤ Structure σ)
    {s t : J → σ.SortType} (p : ∀ j, OperationWord σ (s j) (t j))
    (M : ∀ j, Marks A (p j))
    (o : ∀ j, states A (t j) ⟶ CategoryOfElements.π X ⋙ V j)
    (inh : ∀ j i, Nonempty ((M j).family.obj i))
    (same : ∀ j i a b, ((M j).movingReading (o j)).app i a =
      ((M j).movingReading (o j)).app i b)
    {i k : R} (f : i ⟶ k) (x : X.obj i) (j : J)
    (m : (M j).family.obj (X.elementsMk k (X.map f x))) :
    let observations := generated X V (fun j => (M j).movingQuery (o j) (inh j) (same j))
    let y := X.elementsMk k (X.map f x)
    ((Subfunctor.range observations).toFunctor.map f
      ((Subfunctor.toRange observations).app i x)).val j =
      readWord (p j) (A.obj y) ((o j).app y) ⟨m.val, (M j).inside y m.property⟩ :=
  (image_map X V (fun j => (M j).movingQuery (o j) (inh j) (same j)) f x j).trans
    ((M j).movingQuery_apply (o j) (inh j) (same j) _ m)

end SHIGURE.Query
