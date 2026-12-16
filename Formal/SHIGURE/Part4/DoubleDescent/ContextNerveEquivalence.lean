import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveData
import Mathlib.CategoryTheory.Equivalence

/-! # The context descent category in Definitions 10.2 and 10.4

## Implementation notes

Evaluation on the chosen intersections keeps the local objects and
arrows used in the mixed square of Theorem 10.6. We give the inverse on
each hom set explicitly using `Data.ofSquares`. Choosing preimages via
an abstract inverse equivalence would obscure the component formula.
On objects, restriction to smaller contexts gives a preimage by equality.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C)
  {I : Type t} (U : I → C)

/-- Evaluate Definition 10.2 on the intersections used for the context
transition in Definition 10.4. -/
def encode : Inclusion.Data F U ⥤ (valid F m U).FullSubcategory where
  obj A := pack (A.pairs m)
  map f := ObjectProperty.homMk ⟨f.app, by
    funext a
    exact (f.comm a.1 a.2 (m.left _ _) (m.right _ _)).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation keeps the local realizations of Definition 10.2. -/
theorem encode_obj (A : Inclusion.Data F U) (i : I) :
    ((encode F m U).obj A).obj.obj i = A.obj i := rfl

/-- The transition at an ordered pair uses the prescribed identification
from the second patch to the first. -/
theorem encode_edge (A : Inclusion.Data F U) (i j : I) :
    edge ((encode F m U).obj A).obj i j = A.iso i j (m.left _ _) (m.right _ _) := rfl

/-- Evaluation keeps every component of a structure-preserving map. -/
theorem encode_map {A B : Inclusion.Data F U} (f : A ⟶ B) (i : I) :
    ((encode F m U).map f).hom.app i = f.app i := rfl

/-- Recover all squares of Definition 10.2 from the components of the
transition square at the chosen intersections. -/
def fullyFaithfulEncode : (encode F m U).FullyFaithful where
  preimage {A B} f := Data.ofSquares m (A := A) (B := B) f.hom.app fun i j =>
    (congrFun f.hom.comm (i, j)).symm
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The recovered map uses exactly the given chart components. -/
theorem preimage_app {A B : Inclusion.Data F U}
    (f : (encode F m U).obj A ⟶ (encode F m U).obj B) (i : I) :
    ((fullyFaithfulEncode F m U).preimage f).app i = f.hom.app i := rfl

/-- Extending a checked transition to all common subcontexts realizes it
with the original identifications on the intersections. -/
theorem encode_obj_extend (A : (valid F m U).FullSubcategory) :
    (encode F m U).obj (pairs A).extend = A :=
  (congrArg pack (pairs A).extend_pairs).trans (pack_pairs A)

/-- The context transition presentation for Theorem 10.6 is equivalent
to the descent category of Definition 10.2, including all morphisms. -/
theorem encode_isEquivalence : (encode F m U).IsEquivalence where
  faithful := (fullyFaithfulEncode F m U).faithful
  full := (fullyFaithfulEncode F m U).full
  essSurj := (encode F m U).essSurj_of_surj fun A =>
    ⟨(pairs A).extend, encode_obj_extend F m U A⟩

end SHIGURE.Inclusion.Nerve
