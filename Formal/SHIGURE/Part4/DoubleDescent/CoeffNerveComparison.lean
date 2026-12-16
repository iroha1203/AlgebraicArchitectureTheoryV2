import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence

/-! # The coefficient comparison in the transition presentation of Theorem 10.6

## Implementation notes

The choice of quasi-inverse does not enter the forward functor. Its
chart maps and its comparison isomorphisms are those of the original
pseudofunctor. On the overlap side we forget the equations after
encoding, retaining full faithfulness.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Restrict a global object to its family and the canonical overlap isomorphisms. -/
def compare : F.obj (.mk (op X)) ⥤ (valid F f).FullSubcategory :=
  comparison F f ⋙ encode F f

/-- The local object is the actual pullback. -/
theorem compare_obj (M : F.obj (.mk (op X))) (i : ι) :
    ((compare F f).obj M).obj.obj i = (F.map (f i).op.toLoc).toFunctor.obj M := rfl

/-- The local arrow is the actual pullback of the given arrow. -/
theorem compare_map {M N : F.obj (.mk (op X))} (g : M ⟶ N) (i : ι) :
    ((compare F f).map g).hom.app i = (F.map (f i).op.toLoc).toFunctor.map g := rfl

/-- The geometric overlap comparison comes from the original pseudofunctor. -/
theorem compare_edge (M : F.obj (.mk (op X))) (i j : ι) :
    edge ((compare F f).obj M).obj i j =
      descentOverlapIso ((F.toDescentData f).obj M) i j := rfl

/-- Any one-direction comparison equivalence gives the required chart equivalence. -/
theorem compare_isEquivalence [(comparison F f).IsEquivalence] :
    (compare F f).IsEquivalence := by
  letI := encode_isEquivalence F f
  change (comparison F f ⋙ encode F f).IsEquivalence
  infer_instance

/-- On the overlap side, all maps are recovered even with the equations forgotten. -/
theorem compare_fullyFaithful [(comparison F f).IsEquivalence] :
    (compare F f ⋙ (valid F f).ι).Full ∧ (compare F f ⋙ (valid F f).ι).Faithful := by
  letI := compare_isEquivalence F f
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.CoeffPairs.Nerve
