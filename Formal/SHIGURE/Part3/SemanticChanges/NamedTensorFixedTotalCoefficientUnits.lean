import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalNativeCoefficientUnits

/-! # Unit coherence in the rooted fixed tensor total category -/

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

/-- The rooted total tower starting with identity is the rooted coefficient
image of the fixed unit. -/
theorem rootedTotalCoefficientTower_leftUnit {S T : Under R} (f : S ⟶ T)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficientTower E names rep rep_eq kept data (𝟙 S) f).hom.app A ≫
        eqToHom (congrArg (fun a : S ⟶ T =>
          (rootedTotalCoefficient E names rep rep_eq kept data a).obj A) (Category.id_comp f)) =
      (rootedTotalCoefficient E names rep rep_eq kept data f).map
        ((rootedTotalCoefficientUnit E names rep rep_eq kept data S).hom.app A) := by
  change _ ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  apply Subtype.ext
  let B := (rootedTotalCoefficient E names rep rep_eq kept data (𝟙 S)).obj A
  let refix := (rootedTotalCoefficientInclusion E names rep rep_eq kept data f).app A
  let refixAtB := (rootedTotalCoefficientInclusion E names rep rep_eq kept data f).app B
  let refixId := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 S)).app A
  let unit := (mixedTotalCoefficientUnit E S.right).app A.val
  let G := mixedTotalCoefficientChange E f.right
  have tower : (mixedTotalCoefficientComposition E (𝟙 S.right) f.right).hom.app A.val =
      G.map unit.hom :=
    mixedTotalCoefficient_leftUnit E names rep rep_eq kept f.right (rootedData data S) A
  change (refixAtB.inv ≫ G.map refixId.inv) ≫
        (mixedTotalCoefficientComposition E (𝟙 S.right) f.right).hom.app A.val ≫ refix.hom =
      refixAtB.inv ≫ G.map (refixId.inv ≫ unit.hom) ≫ refix.hom
  simp only [tower, Functor.map_comp, Category.assoc]

/-- The rooted total tower ending with identity is the fixed unit at the
rooted coefficient image. -/
theorem rootedTotalCoefficientTower_rightUnit {S T : Under R} (f : S ⟶ T)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficientTower E names rep rep_eq kept data f (𝟙 T)).hom.app A ≫
        eqToHom (congrArg (fun a : S ⟶ T =>
          (rootedTotalCoefficient E names rep rep_eq kept data a).obj A) (Category.comp_id f)) =
      (rootedTotalCoefficientUnit E names rep rep_eq kept data T).hom.app
        ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A) := by
  change _ ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  apply Subtype.ext
  let refix := (rootedTotalCoefficientInclusion E names rep rep_eq kept data f).app A
  let B := (rootedTotalCoefficient E names rep rep_eq kept data f).obj A
  let refixId := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 T)).app B
  let unit := mixedTotalCoefficientUnit E T.right
  let H := mixedTotalCoefficientChange E (𝟙 T.right)
  have tower : (mixedTotalCoefficientComposition E f.right (𝟙 T.right)).hom.app A.val =
      unit.hom.app ((mixedTotalCoefficientChange E f.right).obj A.val) :=
    mixedTotalCoefficient_rightUnit E names rep rep_eq kept f.right (rootedData data S) A
  change (refixId.inv ≫ H.map refix.inv) ≫
        (mixedTotalCoefficientComposition E f.right (𝟙 T.right)).hom.app A.val ≫ refix.hom =
      refixId.inv ≫ unit.hom.app B.val
  have natural : H.map refix.inv ≫ unit.hom.app ((mixedTotalCoefficientChange E f.right).obj A.val) =
      unit.hom.app B.val ≫ refix.inv :=
    unit.hom.naturality refix.inv
  rw [Category.assoc, tower, ← Category.assoc (H.map refix.inv)]
  refine (congrArg (fun a => refixId.inv ≫ a ≫ refix.hom) natural).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
