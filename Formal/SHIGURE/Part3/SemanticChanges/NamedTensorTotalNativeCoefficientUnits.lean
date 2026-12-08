import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalCoefficientVertical

/-! # Native unit coherence in the original tensor total category -/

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

/-- At every original fixed total model the tower beginning with identity is
scalar extension of the original total unit. -/
theorem mixedTotalCoefficient_leftUnit {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (data : TensorStructure R K) (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientComposition E (𝟙 R) b).hom.app A.val =
      (mixedTotalCoefficientChange E b).map ((mixedTotalCoefficientUnit E R).hom.app A.val) := by
  let i := A.val.base
  let ιR := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) i
  let ιS := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E S) i
  let unit := (modelScalarUnit (E.obj i) R).hom.app A.val.fiber
  have native :
      (modelScalarTower (E.obj i) (𝟙 R) b).hom.app A.val.fiber =
        (coefficientChange (E.obj i) b).map unit := by
    letI : Algebra R S := b.hom.toRingHom.toAlgebra
    apply ObjectProperty.hom_ext
    exact structureScalarTower_leftUnit (k := R) (R := S) A.val.fiber.obj
  calc
    _ = ιS.map ((modelScalarTower (E.obj i) (𝟙 R) b).hom.app A.val.fiber) :=
      mixedTotalCoefficientComposition_component E names rep rep_eq kept (𝟙 R) b data A
    _ = ιS.map ((coefficientChange (E.obj i) b).map unit) := congrArg ιS.map native
    _ = (mixedTotalCoefficientChange E b).map (ιR.map unit) :=
      (mixedTotalCoefficientChange_vertical E b i unit).symm
    _ = _ := congrArg (mixedTotalCoefficientChange E b).map
      (mixedTotalCoefficientUnit_component E names rep rep_eq kept R data A).symm

/-- At every original fixed total model the tower ending with identity is
the original total unit on the scalar image. -/
theorem mixedTotalCoefficient_rightUnit {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (data : TensorStructure R K) (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientComposition E b (𝟙 S)).hom.app A.val =
      (mixedTotalCoefficientUnit E S).hom.app ((mixedTotalCoefficientChange E b).obj A.val) := by
  let i := A.val.base
  let ι := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E S) i
  let Ab := (fixedTotalCoefficientChange E names rep rep_eq kept b data).obj A
  let unit := (modelScalarUnit (E.obj i) S).hom.app ((coefficientChange (E.obj i) b).obj A.val.fiber)
  have native : (modelScalarTower (E.obj i) b (𝟙 S)).hom.app A.val.fiber = unit := by
    letI : Algebra R S := b.hom.toRingHom.toAlgebra
    apply ObjectProperty.hom_ext
    exact structureScalarTower_rightUnit (k := R) (R := S) A.val.fiber.obj
  calc
    _ = ι.map ((modelScalarTower (E.obj i) b (𝟙 S)).hom.app A.val.fiber) :=
      mixedTotalCoefficientComposition_component E names rep rep_eq kept b (𝟙 S) data A
    _ = ι.map unit := congrArg ι.map native
    _ = _ := (mixedTotalCoefficientUnit_component E names rep rep_eq kept S
      ((fixedDataChange b).obj data) Ab).symm

end SHIGURE.SemanticChanges.TensorTheory
