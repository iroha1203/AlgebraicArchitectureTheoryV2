import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalCoefficientVertical

/-! # Native coefficient associativity in the original tensor total category -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))

/-- The native three-stage comparison on total maps is the original
three-stage comparison at the whole native model in its original theory. -/
theorem mixedTotalCoefficient_assoc {R S T U : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ U) (data : TensorStructure R K)
    (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientChange E d).map ((mixedTotalCoefficientComposition E b c).hom.app A.val) ≫
        (mixedTotalCoefficientComposition E (b ≫ c) d).hom.app A.val =
      (mixedTotalCoefficientComposition E c d).hom.app ((mixedTotalCoefficientChange E b).obj A.val) ≫
        (mixedTotalCoefficientComposition E b (c ≫ d)).hom.app A.val := by
  let i := A.val.base
  let ιT := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E T) i
  let ιU := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E U) i
  let Ab := (fixedTotalCoefficientChange E names rep rep_eq kept b data).obj A
  let f := (modelScalarTower (E.obj i) b c).hom.app A.val.fiber
  let g := (modelScalarTower (E.obj i) (b ≫ c) d).hom.app A.val.fiber
  let h := (modelScalarTower (E.obj i) c d).hom.app
    ((coefficientChange (E.obj i) b).obj A.val.fiber)
  let l := (modelScalarTower (E.obj i) b (c ≫ d)).hom.app A.val.fiber
  have ab :
      (mixedTotalCoefficientComposition E c d).hom.app ((mixedTotalCoefficientChange E b).obj A.val) =
        ιU.map h :=
    mixedTotalCoefficientComposition_component E names rep rep_eq kept c d ((fixedDataChange b).obj data) Ab
  rw [mixedTotalCoefficientComposition_component E names rep rep_eq kept b c data A,
    mixedTotalCoefficientComposition_component E names rep rep_eq kept (b ≫ c) d data A,
    mixedTotalCoefficientComposition_component E names rep rep_eq kept b (c ≫ d) data A, ab]
  change (mixedTotalCoefficientChange E d).map (ιT.map f) ≫ ιU.map g =
      ιU.map h ≫ ιU.map l
  rw [mixedTotalCoefficientChange_vertical, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg ιU.map
  letI : Algebra R S := b.hom.toRingHom.toAlgebra
  letI : Algebra S T := c.hom.toRingHom.toAlgebra
  letI : Algebra T U := d.hom.toRingHom.toAlgebra
  letI : Algebra R T := (b ≫ c).hom.toRingHom.toAlgebra
  letI : Algebra S U := (c ≫ d).hom.toRingHom.toAlgebra
  letI : Algebra R U := (b ≫ (c ≫ d)).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  apply ObjectProperty.hom_ext
  exact structureScalarTower_three (k := R) (R := S) (S := T) (T := U) A.val.fiber.obj

end SHIGURE.SemanticChanges.TensorTheory
