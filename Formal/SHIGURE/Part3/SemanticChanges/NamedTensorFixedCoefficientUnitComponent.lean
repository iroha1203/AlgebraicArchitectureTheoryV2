import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnitData
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-!
# The native coefficient unit inside the specified tensor fiber

## Implementation notes

Read the unit from the native scalar unit using the actual strict datum comparison. An
independently chosen fixed-fiber unit would require a new proof identifying its underlying
native map.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

/-- Model isomorphisms agreeing on the whole reduct induce a comparison
inside the common specified fiber, with the original inverse. -/
def compareFixedTargets {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
    (p : C ⥤ D) {d : D} {X : C} {A B : p.Fiber d}
    (u : X ≅ A.val) (v : X ≅ B.val)
    (same : p.map v.hom ≫ eqToHom B.property = p.map u.hom ≫ eqToHom A.property) :
    A ≅ B := by
  refine fiberIso p (u.symm ≪≫ v) ?_
  change p.map (u.inv ≫ v.hom) ≫ eqToHom B.property = eqToHom A.property
  simp only [Functor.map_comp, Category.assoc]
  exact (congrArg (fun f => (p.mapIso u).inv ≫ f) same).trans (Iso.inv_hom_id_assoc _ _)

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The coefficient unit compares the generated entire model with the
original one in the same independent fixed fiber. -/
def rootedCoefficientUnitComponent (names : Subsignature K P.signature)
    (S : Under R) (A : FixedModels names S.right (rootedData data S)) :
    (rootedCoefficient data names (𝟙 S)).obj A ≅ A := by
  let changed := (fixedCoefficientChange names (𝟙 S.right) (rootedData data S)).obj A
  let moved := rebasePoint names S.right (rootedDataMap data (𝟙 S)) changed
  let unit := (modelScalarUnit P S.right).app A.val
  change moved.1 ≅ A
  refine NativeFixedReduct.compareFixedTargets (fixedReduct names S.right)
    moved.2.val unit ?_
  have source := fixed_coefficient_unit_reduct_square names S.right (rootedData data S) A
  calc
    _ = eqToHom changed.property ≫ (fixedDataUnit S.right (rootedData data S)).hom := source
    _ = eqToHom changed.property ≫ (rootedDataMap data (𝟙 S)).hom :=
      congrArg (fun e => eqToHom changed.property ≫ e.hom) (rootedDataMap_id data S).symm
    _ = _ := moved.2.property.symm

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
