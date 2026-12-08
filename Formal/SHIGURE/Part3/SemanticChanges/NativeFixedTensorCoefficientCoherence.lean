import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberConsumers

/-! # Native fixed tensor coefficient unit and tower comparisons

The original ambient model comparisons commute with the original shared data comparisons.
-/

universe u j h
noncomputable section


namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
section FixedCoefficients
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))

/-- The original native scalar-unit model iso enters the actual total category through its existing fiber inclusion. -/
def fixedTotalNativeUnit (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientChange E (𝟙 R)).obj A.val ≅ A.val :=
  (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) A.val.base).mapIso
    ((modelScalarUnit (E.obj A.val.base) R).app A.val.fiber)

/-- The native unit compares the actual original model and actual data simultaneously, including both fixed endpoint equalities. -/
theorem fixed_total_native_unit_square (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    (A : FixedTotal E names rep rep_eq kept R data) :
    (fixedTotalReduct E names rep rep_eq kept R).map
        (fixedTotalNativeUnit E names rep rep_eq kept R data A).hom ≫ eqToHom A.property =
      eqToHom (((fixedTotalCoefficientChange E names rep rep_eq kept (𝟙 R) data).obj A).property) ≫
        (fixedDataUnit R data).hom := by
  change (fixedTotalReduct E names rep rep_eq kept R).map
      (NativeFixedReduct.verticalArrow (mixedModels E R) A.val.base
        ((modelScalarUnit (E.obj A.val.base) R).hom.app A.val.fiber)) ≫ eqToHom A.property = _
  rw [fixedTotalReduct_vertical]
  exact fixed_coefficient_unit_reduct_square (P := E.obj A.val.base) (names A.val.base) R data
    (⟨A.val.fiber,A.property⟩ : FixedModels (P := E.obj A.val.base) (names A.val.base) R data)

/-- The original two-stage native model iso enters the actual total category with its original theory identity. -/
def fixedTotalNativeComposition {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : TensorStructure R K) (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientChange E c).obj ((mixedTotalCoefficientChange E b).obj A.val) ≅
      (mixedTotalCoefficientChange E (b ≫ c)).obj A.val :=
  (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E T) A.val.base).mapIso
    ((modelScalarTower (E.obj A.val.base) b c).app A.val.fiber)

/-- The full two-stage comparison retains the independent original ambient and data comparisons, without retargeting to one data fiber. -/
theorem fixed_total_native_composition_square {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : TensorStructure R K) (A : FixedTotal E names rep rep_eq kept R data) :
    let Ab := (fixedTotalCoefficientChange E names rep rep_eq kept b data).obj A
    let Abc := (fixedTotalCoefficientChange E names rep rep_eq kept c ((fixedDataChange b).obj data)).obj Ab
    let Adirect := (fixedTotalCoefficientChange E names rep rep_eq kept (b ≫ c) data).obj A
    (fixedTotalReduct E names rep rep_eq kept T).map
        (fixedTotalNativeComposition E names rep rep_eq kept b c data A).hom ≫ eqToHom Adirect.property =
      eqToHom Abc.property ≫ (fixedDataComposition b c data).hom := by
  dsimp only
  change (fixedTotalReduct E names rep rep_eq kept T).map
      (NativeFixedReduct.verticalArrow (mixedModels E T) A.val.base
        ((modelScalarTower (E.obj A.val.base) b c).hom.app A.val.fiber)) ≫ _ = _
  rw [fixedTotalReduct_vertical]
  exact fixed_coefficient_tower_reduct_square (P := E.obj A.val.base) (names A.val.base) b c data
    (⟨A.val.fiber,A.property⟩ : FixedModels (P := E.obj A.val.base) (names A.val.base) R data)
end FixedCoefficients
end SHIGURE.SemanticChanges.TensorTheory
