import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerTransport
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerComponent
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalNativeCoefficientComponents

/-! # The actual compositor inside the rooted fixed tensor total category

## Implementation notes

Both composites reach the same prescribed rooted datum. The native
coefficient compositor and the actual vertical refixes supply the ambient
comparison, and the reduct square lifts it into that fixed fiber. Building a
compositor from separate row maps would duplicate their theory-change compatibility.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The iterated and direct rooted changes compare inside their shared strict
total fiber by the native tower and the actual total refix comparisons. -/
def rootedTotalCoefficientTowerComponent {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    ((rootedTotalCoefficient E names rep rep_eq kept data f ⋙
      rootedTotalCoefficient E names rep rep_eq kept data g).obj A) ≅
      (rootedTotalCoefficient E names rep rep_eq kept data (f ≫ g)).obj A := by
  let p := fixedTotalReduct E names rep rep_eq kept U.right
  let Af := (fixedTotalCoefficientChange E names rep rep_eq kept f.right (rootedData data S)).obj A
  let B := rebaseTotalPoint E names rep rep_eq kept T.right (rootedDataMap data f) Af
  let C₀ := (fixedTotalCoefficientChange E names rep rep_eq kept g.right
    ((fixedDataChange f.right).obj (rootedData data S))).obj Af
  let C₁ := (fixedTotalCoefficientChange E names rep rep_eq kept g.right (rootedData data T)).obj B.1
  let C₂ := rebaseTotalPoint E names rep rep_eq kept U.right (rootedDataMap data g) C₁
  let D₀ := (fixedTotalCoefficientChange E names rep rep_eq kept
    (f ≫ g).right (rootedData data S)).obj A
  let D₁ := rebaseTotalPoint E names rep rep_eq kept U.right (rootedDataMap data (f ≫ g)) D₀
  let first : C₀.val ≅ C₁.val := (mixedTotalCoefficientChange E g.right).mapIso B.2.val
  let tower : C₀.val ≅ D₀.val := (mixedTotalCoefficientComposition E f.right g.right).app A.val
  let left := first ≪≫ C₂.2.val
  let right := tower ≪≫ D₁.2.val
  let dataTower := fixedDataComposition f.right g.right (rootedData data S)
  have nativeSquare : p.map tower.hom ≫ eqToHom D₀.property =
      eqToHom C₀.property ≫ dataTower.hom := by
    calc
      _ = p.map (fixedTotalNativeComposition E names rep rep_eq kept
            f.right g.right (rootedData data S) A).hom ≫ eqToHom D₀.property :=
        congrArg (fun a : C₀.val ⟶ D₀.val => p.map a ≫ eqToHom D₀.property)
          (mixedTotalCoefficientComposition_component E names rep rep_eq kept
            f.right g.right (rootedData data S) A)
      _ = _ := fixed_total_native_composition_square E names rep rep_eq kept
        f.right g.right (rootedData data S) A
  change C₂.1 ≅ D₁.1
  refine NativeFixedReduct.compareFixedTargets p left right ?_
  have leftSquare : p.map left.hom ≫ eqToHom C₂.1.property =
      eqToHom C₀.property ≫ ((fixedDataChange g.right).map (rootedDataMap data f).hom ≫
        (rootedDataMap data g).hom) :=
    NativeFixedReduct.paste_fixed_squares p C₀ C₁ C₂.1 first.hom C₂.2.val.hom
      ((fixedDataChange g.right).map (rootedDataMap data f).hom) (rootedDataMap data g).hom
      (rootedTotalCoefficient_first_reduct E names rep rep_eq kept data f g A) C₂.2.property
  have rightSquare : p.map right.hom ≫ eqToHom D₁.1.property =
      eqToHom C₀.property ≫ (dataTower.hom ≫ (rootedDataMap data (f ≫ g)).hom) :=
    NativeFixedReduct.paste_fixed_squares p C₀ D₀ D₁.1 tower.hom D₁.2.val.hom
      dataTower.hom (rootedDataMap data (f ≫ g)).hom nativeSquare D₁.2.property
  exact rightSquare.trans ((congrArg (fun a => eqToHom C₀.property ≫ a)
    (rootedDataMap_comp data f g)).symm.trans leftSquare.symm)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
