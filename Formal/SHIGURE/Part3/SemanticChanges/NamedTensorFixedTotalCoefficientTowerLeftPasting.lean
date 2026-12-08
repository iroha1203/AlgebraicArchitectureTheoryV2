import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTower

/-! # Read the first of the two fixed three-stage tower composites -/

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

/-- The included fixed tower intertwines the two generated refixes with
the original native tower. -/
theorem rootedTotalCoefficientTower_square {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).hom.app A ≫
        ((rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app A).val =
      (mixedTotalCoefficientComposition E f.right g.right).hom.app A.val ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)).hom.app A := by
  let iterated := (rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).app A
  let tower := (mixedTotalCoefficientComposition E f.right g.right).app A.val
  let direct := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)).app A
  change iterated.hom ≫ iterated.inv ≫ tower.hom ≫ direct.hom =
    tower.hom ≫ direct.hom
  exact Iso.hom_inv_id_assoc iterated _

/-- After the three actual refixes, the fixed path that first combines
the initial two steps reads as the corresponding original native path. -/
theorem rootedTotalCoefficientTower_leftPasting {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    let H := mixedTotalCoefficientChange E h.right
    let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data h
    let B := (rootedTotalCoefficient E names rep rep_eq kept data g).obj ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A)
    let t := (rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app A
    let t' := (rootedTotalCoefficientTower E names rep rep_eq kept data (f ≫ g) h).hom.app A
    (H.map ((rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).hom.app A) ≫
        r.hom.app B) ≫ ((rootedTotalCoefficient E names rep rep_eq kept data h).map t).val ≫ t'.val =
      H.map ((mixedTotalCoefficientComposition E f.right g.right).hom.app A.val) ≫
        (mixedTotalCoefficientComposition E (f ≫ g).right h.right).hom.app A.val ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data ((f ≫ g) ≫ h)).hom.app A := by
  dsimp only
  let H := mixedTotalCoefficientChange E h.right
  let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data h
  let B := (rootedTotalCoefficient E names rep rep_eq kept data g).obj ((rootedTotalCoefficient E names rep rep_eq kept data f).obj A)
  let C := (rootedTotalCoefficient E names rep rep_eq kept data (f ≫ g)).obj A
  let t := (rootedTotalCoefficientTower E names rep rep_eq kept data f g).hom.app A
  let t' := (rootedTotalCoefficientTower E names rep rep_eq kept data (f ≫ g) h).hom.app A
  let r₂ := (rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).hom.app A
  let r₁ := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)).hom.app A
  let n := (mixedTotalCoefficientComposition E f.right g.right).hom.app A.val
  have natural : H.map t.val ≫ r.hom.app C =
      r.hom.app B ≫ ((rootedTotalCoefficient E names rep rep_eq kept data h).map t).val :=
    r.hom.naturality t
  have step : (H.map r₁ ≫ r.hom.app C) ≫ t'.val =
      (mixedTotalCoefficientComposition E (f ≫ g).right h.right).hom.app A.val ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data ((f ≫ g) ≫ h)).hom.app A :=
    rootedTotalCoefficientTower_square E names rep rep_eq kept data (f ≫ g) h A
  change (H.map r₂ ≫ r.hom.app B) ≫ ((rootedTotalCoefficient E names rep rep_eq kept data h).map t).val ≫
      t'.val = _
  calc
    _ = (H.map r₂ ≫ H.map t.val) ≫ r.hom.app C ≫ t'.val := by
      simpa only [Category.assoc] using congrArg (fun a => H.map r₂ ≫ a ≫ t'.val)
        natural.symm
    _ = H.map n ≫ ((H.map r₁ ≫ r.hom.app C) ≫ t'.val) := by
      rw [← Functor.map_comp, rootedTotalCoefficientTower_square E names rep rep_eq kept data f g A,
        Functor.map_comp]
      simp only [Category.assoc, n, r₁]
    _ = _ := by rw [step]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
