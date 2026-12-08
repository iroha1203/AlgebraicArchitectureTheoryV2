import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerLeftPasting

/-! # Read the whole fixed coefficient comparisons on the original total model -/

universe u j h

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

/-- The full fixed unit is the original native unit after the actual source refix. -/
theorem rootedTotalCoefficientUnit_square (S : Under R)
    (X : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 S)).hom.app X ≫
        ((rootedTotalCoefficientUnit E names rep rep_eq kept data S).hom.app X).val =
      (mixedTotalCoefficientUnit E S.right).hom.app X.val := by
  let r := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 S)).app X
  let e := (mixedTotalCoefficientUnit E S.right).app X.val
  change r.hom ≫ r.inv ≫ e.hom = e.hom
  exact Iso.hom_inv_id_assoc r e.hom

/-- Read the actual fixed unit on the original total model via its native comparison. -/
theorem rootedTotalCoefficientUnit_original (S : Under R)
    (X : FixedTotal E names rep rep_eq kept S.right (rootedData data S))
    {M : TotalCategory (mixedSemantics E S.right)} (e : X.val ≅ M) :
    (mixedTotalCoefficientChange E (𝟙 S.right)).map e.inv ≫
        ((rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 S)).hom.app X ≫
          ((rootedTotalCoefficientUnit E names rep rep_eq kept data S).hom.app X).val) ≫ e.hom =
      (mixedTotalCoefficientUnit E S.right).hom.app M := by
  rw [rootedTotalCoefficientUnit_square]
  exact (mixedTotalCoefficientUnit E S.right).hom.naturality_1 e

/-- Read the actual two-step fixed comparator on the same original total model. -/
theorem rootedTotalCoefficientTower_original {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (X : FixedTotal E names rep rep_eq kept S.right (rootedData data S))
    {M : TotalCategory (mixedSemantics E S.right)} (e : X.val ≅ M) :
    (mixedTotalCoefficientChange E f.right ⋙ mixedTotalCoefficientChange E g.right).map e.inv ≫
      (((rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).hom.app X ≫
          ((rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app X).val) ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)).inv.app X) ≫
      (mixedTotalCoefficientChange E (f ≫ g).right).map e.hom =
        (mixedTotalCoefficientComposition E f.right g.right).hom.app M := by
  let r := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)).app X
  let t := (mixedTotalCoefficientComposition E f.right g.right).hom
  rw [rootedTotalCoefficientTower_square]
  change _ ≫ ((t.app X.val ≫ r.hom) ≫ r.inv) ≫ _ = _
  rw [Category.assoc (t.app X.val), r.hom_inv_id]
  exact (congrArg (fun a =>
    (mixedTotalCoefficientChange E f.right ⋙ mixedTotalCoefficientChange E g.right).map e.inv ≫
      a ≫ (mixedTotalCoefficientChange E (f ≫ g).right).map e.hom)
    (Category.comp_id (t.app X.val))).trans (t.naturality_1 e)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
