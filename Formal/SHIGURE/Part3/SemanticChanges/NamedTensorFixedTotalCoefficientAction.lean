import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorDataIsoTotalRebase
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # Rooted coefficient change of the original variable tensor total category -/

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

/-- Apply actual total scalar extension and refix at the prescribed rooted data. -/
def rootedTotalCoefficient {S T : Under R} (f : S ⟶ T) :
    FixedTotal E names rep rep_eq kept S.right (rootedData data S) ⥤
      FixedTotal E names rep rep_eq kept T.right (rootedData data T) :=
  fixedTotalCoefficientChange E names rep rep_eq kept f.right (rootedData data S) ⋙
    rebaseTotal E names rep rep_eq kept T.right (rootedDataMap data f)

/-- The fixed coefficient action reads in the original whole total category
through the actual vertical refix isomorphisms. -/
def rootedTotalCoefficientInclusion {S T : Under R} (f : S ⟶ T) :
    Functor.Fiber.fiberInclusion ⋙ mixedTotalCoefficientChange E f.right ≅
      rootedTotalCoefficient E names rep rep_eq kept data f ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerLeft
    (fixedTotalCoefficientChange E names rep rep_eq kept f.right (rootedData data S))
    (rebaseTotalInclusion E names rep rep_eq kept T.right (rootedDataMap data f))

/-- Undoing the refix comparisons at both endpoints reads the entire actual
coefficient image of any original total map. -/
theorem rootedTotalCoefficient_nativeMap {S T : Under R} (f : S ⟶ T)
    {A B : FixedTotal E names rep rep_eq kept S.right (rootedData data S)} (H : A ⟶ B) :
    let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data f
    r.hom.app A ≫ ((rootedTotalCoefficient E names rep rep_eq kept data f).map H).val ≫ r.inv.app B =
      (mixedTotalCoefficientChange E f.right).map H.val := by
  dsimp only
  let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data f
  have natural : (mixedTotalCoefficientChange E f.right).map H.val ≫ r.hom.app B =
      r.hom.app A ≫ ((rootedTotalCoefficient E names rep rep_eq kept data f).map H).val :=
    r.hom.naturality H
  change r.hom.app A ≫ _ ≫ r.inv.app B = _
  rw [← Category.assoc, ← natural, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- After reading the same entire map in the native total category, its
state part is native coefficient change followed by the original interchange. -/
theorem rootedTotalCoefficient_nativeState {S T : Under R} (f : S ⟶ T)
    {A B : FixedTotal E names rep rep_eq kept S.right (rootedData data S)} (H : A ⟶ B) :
    let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data f
    let readout := r.hom.app A ≫
      ((rootedTotalCoefficient E names rep rep_eq kept data f).map H).val ≫ r.inv.app B
    HEq readout.fiber
      (@CategoryStruct.comp ((mixedCoefficientFamily E).fiber T.right A.val.base)
        ((mixedCoefficientFamily E).fiber T.right A.val.base).str.toCategoryStruct _ _ _
        (((mixedCoefficientFamily E).coefficientChange f.right A.val.base).map H.val.fiber)
        (((mixedCoefficientFamily E).interchange f.right H.val.base).hom.app B.val.fiber)) := by
  dsimp only
  exact (congr_arg_heq
    (fun a : (mixedTotalCoefficientChange E f.right).obj A.val ⟶
        (mixedTotalCoefficientChange E f.right).obj B.val => a.fiber)
    (rootedTotalCoefficient_nativeMap E names rep rep_eq kept data f H)).trans
    (mixedTotalCoefficientChange_state E f.right H.val)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
