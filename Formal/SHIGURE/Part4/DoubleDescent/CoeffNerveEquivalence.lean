import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps
import Mathlib.CategoryTheory.Equivalence

/-! # The coefficient descent category in Definitions 10.2 and 10.4

## Implementation notes

The comparison uses the ordered fiber products of Part II so that its
transition squares are exactly the squares used by `ofSquares`. Reconstructing
arrows explicitly keeps each chart map available for Theorem 10.6. Choosing
an inverse by essential surjectivity would hide these components. The inverse
of each edge gives the orientation of θ in Definition 10.2.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Assemble the coefficient data of Definition 10.2 into one transition
and one square per morphism for Definition 10.4. -/
def encode : CoeffPairs.Data F f ⥤ (valid F f).FullSubcategory where
  obj := pack
  map m := ObjectProperty.homMk ⟨((extend F f).map m).hom, by
    funext a
    exact squares m a.1 a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coefficient comparison keeps each chart object of Definition 10.2. -/
theorem encode_obj (D : CoeffPairs.Data F f) (i : ι) :
    ((encode F f).obj D).obj.obj i = D.obj i := rfl

/-- The edge of the encoded object is the Part II overlap isomorphism. -/
theorem encode_edge (D : CoeffPairs.Data F f) (i j : ι) :
    edge ((encode F f).obj D).obj i j = D.overlap i j := rfl

/-- Read θ from the second chart to the first as in Definition 10.2. -/
theorem encode_theta (D : CoeffPairs.Data F f) (i j : ι) :
    (edge ((encode F f).obj D).obj i j).inv = (D.overlap i j).inv := rfl

/-- Encoding keeps every local structure map, including noninvertible maps. -/
theorem encode_map {D E : CoeffPairs.Data F f} (m : D ⟶ E) (i : ι) :
    ((encode F f).map m).hom.app i = ((extend F f).map m).hom i := rfl

/-- The encoded square in the direction of θ in Definition 10.2. -/
theorem encode_theta_comm {D E : CoeffPairs.Data F f} (m : D ⟶ E) (i j : ι) :
    (edge ((encode F f).obj D).obj i j).inv ≫
        (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map
          (((encode F f).map m).hom.app i) =
      (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map
          (((encode F f).map m).hom.app j) ≫
        (edge ((encode F f).obj E).obj i j).inv :=
  CoeffPairs.theta_comm m i j

/-- Recover all the compatibility squares of Definition 10.2 by evaluating
the product square at each ordered pair of charts. -/
def fullyFaithfulEncode : (encode F f).FullyFaithful where
  preimage {D E} g := ofSquares (D := D) (E := E) g.hom.app fun i j =>
    congrFun g.hom.comm (i, j)
  map_preimage _ := rfl
  preimage_map m := ofSquares_squares m

/-- The inverse on morphisms of `encode` recovers the given chart maps. -/
theorem preimage_app {D E : CoeffPairs.Data F f}
    (g : (encode F f).obj D ⟶ (encode F f).obj E) (i : ι) :
    ((extend F f).map ((fullyFaithfulEncode F f).preimage g)).hom i = g.hom.app i := rfl

/-- The coefficient transition presentation used in Theorem 10.6 is
equivalent to the entire descent category of Definition 10.2. -/
theorem encode_isEquivalence : (encode F f).IsEquivalence where
  faithful := (fullyFaithfulEncode F f).faithful
  full := (fullyFaithfulEncode F f).full
  essSurj := (encode F f).essSurj_of_surj fun A => ⟨pairs A, pack_pairs A⟩

end SHIGURE.CoeffPairs.Nerve
