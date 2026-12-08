import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerTransport
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerData
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnitComponent

/-!
# The actual tower comparison within the specified fixed fiber

## Implementation notes

Use the native scalar tower and conjugate it by the two actual comparisons into the chosen
strict fibers. An independently chosen tower isomorphism would lose the equality with the
underlying scalar tower.
-/

universe u v w z
noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

/-- Two reduct squares paste using the shared fixedness equality of the middle model. -/
theorem paste_fixed_squares {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
    (p : C ⥤ D) {a b c : D} (A : p.Fiber a) (B : p.Fiber b) (C' : p.Fiber c)
    (f : A.val ⟶ B.val) (g : B.val ⟶ C'.val) (s : a ⟶ b) (t : b ⟶ c)
    (first : p.map f ≫ eqToHom B.property = eqToHom A.property ≫ s)
    (second : p.map g ≫ eqToHom C'.property = eqToHom B.property ≫ t) :
    p.map (f ≫ g) ≫ eqToHom C'.property = eqToHom A.property ≫ (s ≫ t) := by
  rw [Functor.map_comp, Category.assoc, second, ← Category.assoc, first, Category.assoc]

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The iterated and direct native coefficient models have a comparison
inside the same specified rooted fiber. -/
def rootedCoefficientTowerComponent (names : Subsignature K P.signature)
    {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedModels names S.right (rootedData data S)) :
    ((rootedCoefficient data names f ⋙ rootedCoefficient data names g).obj A) ≅
      (rootedCoefficient data names (f ≫ g)).obj A := by
  let p := fixedReduct names U.right
  let Af := (fixedCoefficientChange names f.right (rootedData data S)).obj A
  let B := rebasePoint names T.right (rootedDataMap data f) Af
  let C₀ := (fixedCoefficientChange names g.right
    ((fixedDataChange f.right).obj (rootedData data S))).obj Af
  let C₁ := (fixedCoefficientChange names g.right (rootedData data T)).obj B.1
  let C₂ := rebasePoint names U.right (rootedDataMap data g) C₁
  let D₀ := (fixedCoefficientChange names (f ≫ g).right (rootedData data S)).obj A
  let D₁ := rebasePoint names U.right (rootedDataMap data (f ≫ g)) D₀
  let firstIso : C₀.val ≅ C₁.val := (coefficientChange P g.right).mapIso B.2.val
  let towerIso : C₀.val ≅ D₀.val := (modelScalarTower P f.right g.right).app A.val
  let left := firstIso ≪≫ C₂.2.val
  let right := towerIso ≪≫ D₁.2.val
  change C₂.1 ≅ D₁.1
  refine NativeFixedReduct.compareFixedTargets p left right ?_
  have leftSquare : p.map left.hom ≫ eqToHom C₂.1.property =
      eqToHom C₀.property ≫ ((fixedDataChange g.right).map (rootedDataMap data f).hom ≫
        (rootedDataMap data g).hom) :=
    NativeFixedReduct.paste_fixed_squares p C₀ C₁ C₂.1 firstIso.hom C₂.2.val.hom
      ((fixedDataChange g.right).map (rootedDataMap data f).hom) (rootedDataMap data g).hom
      (rootedCoefficient_first_reduct data names f g A) C₂.2.property
  have rightSquare : p.map right.hom ≫ eqToHom D₁.1.property =
      eqToHom C₀.property ≫ ((fixedDataComposition f.right g.right (rootedData data S)).hom ≫
        (rootedDataMap data (f ≫ g)).hom) :=
    NativeFixedReduct.paste_fixed_squares p C₀ D₀ D₁.1 towerIso.hom D₁.2.val.hom
      (fixedDataComposition f.right g.right (rootedData data S)).hom (rootedDataMap data (f ≫ g)).hom
      (fixed_coefficient_tower_reduct_square names f.right g.right (rootedData data S) A) D₁.2.property
  exact rightSquare.trans ((congrArg (fun h => eqToHom C₀.property ≫ h)
    (rootedDataMap_comp data f g)).symm.trans leftSquare.symm)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
