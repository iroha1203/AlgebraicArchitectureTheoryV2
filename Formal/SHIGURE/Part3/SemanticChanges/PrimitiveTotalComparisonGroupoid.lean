import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeArrowObjects
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonIsomorphisms
import Mathlib.CategoryTheory.Groupoid

/-! # All primitive changing-theory objects and all independent comparisons

The objects are the literal original theory/model/primitive-quotient data.
The whole actual change groupoid supplies the composition laws. Its entire
Hom type is separately classified by the independently given four component
isomorphisms and the two original theory/state equations.

## Implementation notes

The induced groupoid keeps the independently constructed primitive object sum
while reusing actual composition and inversion. The separate full raw-Hom
equivalence exposes its original four components and equations; an inherited
Hom accessor alone would not describe those primitive comparisons.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Evaluate the independent primitive object in the whole actual change groupoid. -/
def PrimitiveChangeObject.toCore (X : PrimitiveChangeObject.{u}) : ChangeGroupoid TotalModel.{u} :=
  ⟨X.toArrow⟩

/-- All independent primitive objects with every invertible total comparison square. -/
abbrev PrimitiveTotalComparisonGroupoid :=
  InducedCategory (ChangeGroupoid TotalModel.{u}) PrimitiveChangeObject.toCore

/-- Independent theory and original model comparison data satisfying the two
explicit equations, at any two primitive objects. -/
abbrev PrimitiveTotalComparison (X Y : PrimitiveTotalComparisonGroupoid.{u}) :=
  SetTotalComparison X.comparison Y.comparison

namespace PrimitiveTotalComparison

variable {X Y : PrimitiveTotalComparisonGroupoid.{u}}

/-- Original component data determine the complete raw comparison. -/
@[ext] theorem ext {c d : PrimitiveTotalComparison X Y} (same : c.val = d.val) : c = d :=
  Subtype.ext same

/-- Construct the whole primitive-groupoid map from the independent raw components. -/
def toHom (c : PrimitiveTotalComparison X Y) : X ⟶ Y :=
  InducedCategory.homMk ((setTotalComparisonChangeHomEquiv X.comparison Y.comparison) c)

/-- Recover raw component data from every map in the whole primitive groupoid. -/
def ofHom (f : X ⟶ Y) : PrimitiveTotalComparison X Y :=
  (setTotalComparisonChangeHomEquiv X.comparison Y.comparison).symm f.hom

/-- All four independent component isomorphisms survive the map construction. -/
@[simp] theorem ofHom_toHom (c : PrimitiveTotalComparison X Y) : ofHom c.toHom = c :=
  (setTotalComparisonChangeHomEquiv X.comparison Y.comparison).symm_apply_apply c

/-- No actual primitive-groupoid map is omitted by the raw component description. -/
@[simp] theorem toHom_ofHom (f : X ⟶ Y) : (ofHom f).toHom = f := by
  apply InducedCategory.hom_ext
  exact (setTotalComparisonChangeHomEquiv X.comparison Y.comparison).apply_symm_apply f.hom

/-- All raw comparisons are exactly the entire primitive-groupoid Hom type. -/
def homEquiv (X Y : PrimitiveTotalComparisonGroupoid.{u}) :
    PrimitiveTotalComparison X Y ≃ (X ⟶ Y) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

/-- The evaluated map retains the original whole actual Arrow isomorphism. -/
theorem toHom_iso (c : PrimitiveTotalComparison X Y) :
    c.toHom.hom.iso = (setTotalComparisonArrowIsoEquiv X.comparison Y.comparison) c := rfl

/-- Its source theory map is the independent original input. -/
theorem toHom_sourceTheory (c : PrimitiveTotalComparison X Y) :
    c.toHom.hom.iso.hom.left.base = c.val.1.hom := rfl

/-- Its target theory map is the independent other original input. -/
theorem toHom_targetTheory (c : PrimitiveTotalComparison X Y) :
    c.toHom.hom.iso.hom.right.base = c.val.2.1.hom := rfl

/-- Its source state is the original model hom, without choosing new carrier maps. -/
theorem toHom_sourceState (c : PrimitiveTotalComparison X Y) :
    TotalModel.state c.toHom.hom.iso.hom.left = c.val.2.2.1.hom := rfl

/-- Its target state likewise retains the entire independent original model hom. -/
theorem toHom_targetState (c : PrimitiveTotalComparison X Y) :
    TotalModel.state c.toHom.hom.iso.hom.right = c.val.2.2.2.hom := rfl

end PrimitiveTotalComparison

/-- Evaluate every independent primitive object and every raw comparison in the whole change groupoid. -/
def primitiveTotalComparisonFunctor :
    PrimitiveTotalComparisonGroupoid.{u} ⥤ ChangeGroupoid TotalModel.{u} :=
  inducedFunctor PrimitiveChangeObject.toCore

/-- The complete actual comparison Hom is retained by evaluation. -/
def primitiveTotalComparisonFunctorFullyFaithful :
    primitiveTotalComparisonFunctor.{u}.FullyFaithful :=
  fullyFaithfulInducedFunctor PrimitiveChangeObject.toCore

/-- Equality of all original primitive comparison maps is detected by evaluation. -/
instance primitiveTotalComparisonFunctorFaithful : primitiveTotalComparisonFunctor.{u}.Faithful :=
  primitiveTotalComparisonFunctorFullyFaithful.faithful

/-- Every actual comparison between evaluated primitive objects has a primitive preimage. -/
instance primitiveTotalComparisonFunctorFull : primitiveTotalComparisonFunctor.{u}.Full :=
  primitiveTotalComparisonFunctorFullyFaithful.full

/-- Object evaluation retains exactly the original independent primitive arrow. -/
@[simp] theorem primitiveTotalComparisonFunctor_obj (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonFunctor.obj X = X.toCore := rfl

/-- Morphism evaluation is the full actual comparison generated from its original raw data. -/
@[simp] theorem primitiveTotalComparisonFunctor_map {X Y : PrimitiveTotalComparisonGroupoid.{u}}
    (f : X ⟶ Y) : primitiveTotalComparisonFunctor.map f = f.hom := rfl

end SHIGURE.SemanticChanges
