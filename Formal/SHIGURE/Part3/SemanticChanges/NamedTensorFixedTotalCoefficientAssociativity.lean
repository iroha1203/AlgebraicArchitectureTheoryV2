import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerRightPasting
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalNativeCoefficientAssociativity

/-! # Associativity of scalar change on the rooted fixed tensor total category -/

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

/-- Both orders of comparison for three fixed coefficient changes agree at
every model, with the composite arrow identified by associativity in the base. -/
theorem rootedTotalCoefficientTower_assoc {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficient E names rep rep_eq kept data h).map ((rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app A) ≫
        (rootedTotalCoefficientTower E names rep rep_eq kept data (f ≫ g) h).hom.app A ≫
        eqToHom (congrArg (fun a : S ⟶ V => (rootedTotalCoefficient E names rep rep_eq kept data a).obj A)
          (Category.assoc f g h)) =
      (rootedTotalCoefficientTower E names rep rep_eq kept data g h).hom.app ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A) ≫
        (rootedTotalCoefficientTower E names rep rep_eq kept data f (g ≫ h)).hom.app A := by
  change _ ≫ _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  apply Subtype.ext
  let H := mixedTotalCoefficientChange E h.right
  let C := (rootedTotalCoefficient E names rep rep_eq kept data g).obj ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A)
  let refix := H.mapIso ((rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).app A) ≪≫
    (rootedTotalCoefficientInclusion E names rep rep_eq kept data h).app C
  apply (Iso.cancel_iso_hom_left refix _ _).1
  change refix.hom ≫
      ((rootedTotalCoefficient E names rep rep_eq kept data h).map ((rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app A)).val ≫
      ((rootedTotalCoefficientTower E names rep rep_eq kept data (f ≫ g) h).hom.app A).val =
    refix.hom ≫
      ((rootedTotalCoefficientTower E names rep rep_eq kept data g h).hom.app ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A)).val ≫
      ((rootedTotalCoefficientTower E names rep rep_eq kept data f (g ≫ h)).hom.app A).val
  refine (rootedTotalCoefficientTower_leftPasting E names rep rep_eq kept data f g h A).trans
    (Eq.trans ?_ (rootedTotalCoefficientTower_rightPasting E names rep rep_eq kept data f g h A).symm)
  have native :
      H.map ((mixedTotalCoefficientComposition E f.right g.right).hom.app A.val) ≫
          (mixedTotalCoefficientComposition E (f ≫ g).right h.right).hom.app A.val =
        (mixedTotalCoefficientComposition E g.right h.right).hom.app ((mixedTotalCoefficientChange E f.right).obj A.val) ≫
          (mixedTotalCoefficientComposition E f.right (g ≫ h).right).hom.app A.val :=
    mixedTotalCoefficient_assoc E names rep rep_eq kept f.right g.right h.right
      (rootedData data S) A
  simpa only [Category.assoc, H] using congrArg
    (fun a => a ≫ (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ (g ≫ h))).hom.app A) native

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
