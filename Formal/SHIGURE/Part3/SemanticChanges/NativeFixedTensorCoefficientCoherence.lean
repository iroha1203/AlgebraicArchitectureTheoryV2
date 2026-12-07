import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Native fixed tensor coefficient unit and tower comparisons

The original ambient model comparisons commute with the original shared data comparisons.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory TensorRealization
open scoped TensorProduct

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- 等しいnative tensor structure間の輸送はcarrier上では恒等写像とHEq。 -/
private theorem tensor_eq_to_hom_on_sort_heq {R : Type u} [CommRing R]
    {X Y : TensorStructure R K} (h : X = Y) (s : K.SortType) :
    HEq ((eqToHom h).onSort s)
      (LinearMap.id : X.carrier s →ₗ[R] X.carrier s) := by
  cases h
  rfl

/-- 元のnative scalar unitは、元dataのunitと全共有還元で可換する。 -/
theorem fixed_coefficient_unit_reduct_square
    (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) (A : FixedModels (P := P) names R data) :
    (fixedReduct (P := P) names R).map ((modelScalarUnit P R).hom.app A.val) ≫
        eqToHom A.property =
      eqToHom (((fixedCoefficientChange (P := P) names (𝟙 R) data).obj A).property) ≫
        (fixedDataUnit R data).hom := by
  letI := (𝟙 R : R ⟶ R).hom.toRingHom.toAlgebra
  rcases A with ⟨A, rfl⟩
  let data₀ := (fixedReduct (P := P) names R).obj A
  let A₀ : FixedModels (P := P) names R data₀ := ⟨A, rfl⟩
  let changed := (fixedCoefficientChange (P := P) names (𝟙 R) data₀).obj A₀
  have hchanged := changed.property
  simp only [eqToHom_refl, Category.comp_id]
  apply TensorStructure.Hom.ext
  funext s
  have castIdentity := eq_of_heq (tensor_eq_to_hom_on_sort_heq hchanged s)
  change (scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap =
    (scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap.comp
      ((eqToHom hchanged).onSort s)
  rw [castIdentity, LinearMap.comp_id]

/-- 元のnative scalar towerは、iterated/direct両propertyを使って元dataのtowerと可換する。 -/
theorem fixed_coefficient_tower_reduct_square
    (names : Subsignature K P.signature)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (data : TensorStructure R K) (A : FixedModels (P := P) names R data) :
    let Af := (fixedCoefficientChange (P := P) names f data).obj A
    let Afg := (fixedCoefficientChange (P := P) names g ((fixedDataChange f).obj data)).obj Af
    let Adirect := (fixedCoefficientChange (P := P) names (f ≫ g) data).obj A
    (fixedReduct (P := P) names T).map ((modelScalarTower P f g).hom.app A.val) ≫
        eqToHom Adirect.property =
      eqToHom Afg.property ≫ (fixedDataComposition f g data).hom := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  dsimp only
  rcases A with ⟨A, rfl⟩
  let data₀ := (fixedReduct (P := P) names R).obj A
  let A₀ : FixedModels (P := P) names R data₀ := ⟨A, rfl⟩
  let Af := (fixedCoefficientChange (P := P) names f data₀).obj A₀
  let Afg := (fixedCoefficientChange (P := P) names g ((fixedDataChange f).obj data₀)).obj Af
  let Adirect := (fixedCoefficientChange (P := P) names (f ≫ g) data₀).obj A₀
  have hiterated := Afg.property
  have hdirect := Adirect.property
  apply TensorStructure.Hom.ext
  funext s
  have castIterated := eq_of_heq (tensor_eq_to_hom_on_sort_heq hiterated s)
  have castDirect := eq_of_heq (tensor_eq_to_hom_on_sort_heq hdirect s)
  let tower := (scalarTower (k := R) (R := S) (S := T)
    (M := A.obj.carrier (names.val.onSort s))).toLinearMap
  change ((eqToHom hdirect).onSort s).comp tower =
    tower.comp ((eqToHom hiterated).onSort s)
  rw [castDirect, castIterated, LinearMap.id_comp, LinearMap.comp_id]

end SHIGURE.SemanticChanges.TensorTheory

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
