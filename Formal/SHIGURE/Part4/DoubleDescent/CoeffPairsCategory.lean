import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent

/-!
# The coefficient descent category in Definition 10.2

## Implementation notes

Use the actual pairwise and triple fiber products of Part II. Its
transition from first to second is the inverse of θ in Chapter 10.
The unit holds after pulling back along the diagonal, which need not
exhaust a self-intersection for a flat cover. Inducing along extension
to all tests gives mathlib's category laws. The constructor from
squares shows that this adds no compatibility to the pairwise one.
-/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}

/-- The objects use just pairwise isomorphisms, diagonal units, and
the triple cocycle. -/
abbrev Data (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}) (f : ∀ i, U i ⟶ X) :=
  InducedCategory (F.DescentData f) (PairwiseDescentData.toDescentData (F := F) (f := f))

/-- Extend to all test objects, keeping the given chart maps. -/
abbrev extend (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}) (f : ∀ i, U i ⟶ X) :
    Data F f ⥤ F.DescentData f :=
  inducedFunctor _

/-- Every family commuting on the actual overlaps yields a morphism.
There is no assumption that the family consists of isomorphisms. -/
def ofSquares {D E : Data F f} (m : ∀ i, D.obj i ⟶ E.obj i)
    (comm : ∀ i j, (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
        (E.overlap i j).hom = (D.overlap i j).hom ≫
        (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j)) : D ⟶ E :=
  InducedCategory.homMk (D.homToDescentData E.toDescentData m (by
    intro i j
    rw [E.toDescentData_overlapIso]
    exact comm i j))

/-- Extension of a morphism constructed from pairwise squares has the
prescribed components. -/
theorem ofSquares_app {D E : Data F f} (m : ∀ i, D.obj i ⟶ E.obj i)
    (comm : ∀ i j, (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
        (E.overlap i j).hom = (D.overlap i j).hom ≫
        (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j)) (i : ι) :
    ((extend F f).map (ofSquares (D := D) (E := E) m comm)).hom i = m i := rfl

end SHIGURE.CoeffPairs
