import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerTransport

/-! # Scalar extension of the first rooted total comparison -/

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

/-- Extending the first actual total refix compares the original whole
reducts by the extension of that same first data comparison. -/
theorem rootedTotalCoefficient_first_reduct {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    let Af := (fixedTotalCoefficientChange E names rep rep_eq kept f.right (rootedData data S)).obj A
    let B := rebaseTotalPoint E names rep rep_eq kept T.right (rootedDataMap data f) Af
    let iterated := (fixedTotalCoefficientChange E names rep rep_eq kept g.right
      ((fixedDataChange f.right).obj (rootedData data S))).obj Af
    let extended := (fixedTotalCoefficientChange E names rep rep_eq kept g.right
      (rootedData data T)).obj B.1
    (fixedTotalReduct E names rep rep_eq kept U.right).map
        ((mixedTotalCoefficientChange E g.right).map B.2.val.hom) ≫ eqToHom extended.property =
      eqToHom iterated.property ≫ (fixedDataChange g.right).map (rootedDataMap data f).hom := by
  dsimp only
  let Af := (fixedTotalCoefficientChange E names rep rep_eq kept f.right (rootedData data S)).obj A
  let B := rebaseTotalPoint E names rep rep_eq kept T.right (rootedDataMap data f) Af
  exact NativeFixedReduct.transport_reduct_square
    (fixedTotalReduct E names rep rep_eq kept T.right)
    (fixedTotalReduct E names rep rep_eq kept U.right)
    (mixedTotalCoefficientChange E g.right) (fixedDataChange g.right)
    (fixed_total_coefficient_square E names rep rep_eq kept g.right)
    Af B.1 B.2.val.hom (rootedDataMap data f).hom B.2.property

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
