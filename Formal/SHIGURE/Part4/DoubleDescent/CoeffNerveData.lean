import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsCategory
import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The coefficient axis of Definition 10.4 on actual fiber products

## Implementation notes

The first projection supplies the source as in the geometric convention
of Part II. Thus the inverse is the Chapter 10 transition from the second
chart to the first. Use the actual diagonal and the middle triple fiber
product. An equality on the whole self-overlap would impose a stronger
requirement than the unit equation on a flat cover.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Local families over the original coefficient charts. -/
abbrev Charts (U : ι → C) := ∀ i, F.obj (.mk (op (U i)))

/-- All ordered pairs with their actual fiber products. -/
abbrev Overlaps := ∀ a : ι × ι, F.obj (.mk (op (pullback (f a.1) (f a.2))))

/-- The first projection on every ordered pair. -/
def source : Charts F U ⥤ Overlaps F f where
  obj X a := (F.map (pullback.fst (f a.1) (f a.2)).op.toLoc).toFunctor.obj (X a.1)
  map g a := (F.map (pullback.fst (f a.1) (f a.2)).op.toLoc).toFunctor.map (g a.1)
  map_id X := funext fun a =>
    (F.map (pullback.fst (f a.1) (f a.2)).op.toLoc).toFunctor.map_id (X a.1)
  map_comp g h := funext fun a =>
    (F.map (pullback.fst (f a.1) (f a.2)).op.toLoc).toFunctor.map_comp (g a.1) (h a.1)

/-- The second projection on every ordered pair. -/
def target : Charts F U ⥤ Overlaps F f where
  obj X a := (F.map (pullback.snd (f a.1) (f a.2)).op.toLoc).toFunctor.obj (X a.2)
  map g a := (F.map (pullback.snd (f a.1) (f a.2)).op.toLoc).toFunctor.map (g a.2)
  map_id X := funext fun a =>
    (F.map (pullback.snd (f a.1) (f a.2)).op.toLoc).toFunctor.map_id (X a.2)
  map_comp g h := funext fun a =>
    (F.map (pullback.snd (f a.1) (f a.2)).op.toLoc).toFunctor.map_comp (g a.2) (h a.2)

/-- Geometric transitions before testing the diagonal and triple equations. -/
abbrev Raw := Transition.Data (source F f) (target F f)

/-- The transition on the actual fiber product. -/
def edge {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}} {f : ∀ i, U i ⟶ X}
    (A : Raw F f) (i j : ι) :
    (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.obj (A.obj i) ≅
    (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.obj (A.obj j) :=
  Pi.isoApp A.iso (i, j)

/-- The two tests on the original overlap isomorphisms of Definition 10.2. -/
def valid : ObjectProperty (Raw F f) := fun A =>
  (∀ i,
    pullHom (edge A i i).hom (pullback.lift (𝟙 (U i)) (𝟙 (U i)) (by simp))
      (𝟙 (U i)) (𝟙 (U i)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) = 𝟙 _) ∧
  ∀ i j k,
    pullHom (edge A i j).hom
        (pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl rfl ≫
      pullHom (edge A j k).hom
        (pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k)
        (pairwiseTriple_middle_eq f i j k) rfl =
      pullHom (edge A i k).hom (pairwiseTripleOuter f i j k)
        (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

variable {F f}

/-- A checked transition has exactly the data used in Part II. -/
def pairs (A : (valid F f).FullSubcategory) : Data F f :=
  ⟨A.obj.obj, edge A.obj, A.property.1, A.property.2⟩

/-- Assemble the overlap isomorphisms into a single arrow of the product category. -/
def pack (D : Data F f) : (valid F f).FullSubcategory :=
  ⟨⟨D.obj, Pi.isoMk fun a => D.overlap a.1 a.2⟩, D.unit, D.cocycle⟩

/-- Recover the chart family and the original overlap isomorphisms. -/
theorem pairs_pack (D : Data F f) : pairs (pack D) = D := rfl

/-- No additional choice is made by assembling the ordered pairs. -/
theorem pack_pairs (A : (valid F f).FullSubcategory) : pack (pairs A) = A := rfl

end SHIGURE.CoeffPairs.Nerve
