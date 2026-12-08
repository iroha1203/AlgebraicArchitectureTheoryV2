import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorCoefficientCoherence

/-! # Original native unit and tower components of total coefficient change -/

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

/-- The actual total unit reads the original native unit at every fixed object. -/
theorem mixedTotalCoefficientUnit_component (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientUnit E R).hom.app A.val =
      (fixedTotalNativeUnit E names rep rep_eq kept R data A).hom := by
  let i := A.val.base
  let incl := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) i
  have read : (mixedCoefficientFamily E).coefficientUnit R i =
      modelScalarUnit (E.obj i) R :=
    ((tensorRows k).reindex E.op).readCoeffUnit
      ((tensorRows k).reindex_unitNatural E.op tensorUnitNatural)
      ((tensorRows k).reindex_compNatural E.op tensorCompNatural) R i
  change incl.map (((mixedCoefficientFamily E).coefficientUnit R i).hom.app A.val.fiber) ≫ 𝟙 _ =
    incl.map ((modelScalarUnit (E.obj i) R).hom.app A.val.fiber)
  rw [Category.comp_id, read]

/-- The actual total compositor reads the original native tower at every fixed object. -/
theorem mixedTotalCoefficientComposition_component {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : TensorStructure R K)
    (A : FixedTotal E names rep rep_eq kept R data) :
    (mixedTotalCoefficientComposition E b c).hom.app A.val =
      (fixedTotalNativeComposition E names rep rep_eq kept b c data A).hom := by
  let i := A.val.base
  let incl := Pseudofunctor.CoGrothendieck.ι (mixedSemantics E T) i
  have read : (mixedCoefficientFamily E).coefficientComposition b c i =
      modelScalarTower (E.obj i) b c :=
    ((tensorRows k).reindex E.op).readCoeffComp
      ((tensorRows k).reindex_unitNatural E.op tensorUnitNatural)
      ((tensorRows k).reindex_compNatural E.op tensorCompNatural) b c i
  change 𝟙 _ ≫ incl.map (((mixedCoefficientFamily E).coefficientComposition b c i).hom.app
      A.val.fiber) =
    incl.map ((modelScalarTower (E.obj i) b c).hom.app A.val.fiber)
  rw [Category.id_comp, read]

end SHIGURE.SemanticChanges.TensorTheory
