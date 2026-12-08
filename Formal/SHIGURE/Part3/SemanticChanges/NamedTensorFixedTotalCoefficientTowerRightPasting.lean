import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerLeftPasting

/-! # Read the second of the two fixed three-stage tower composites -/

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

/-- With the same three actual refixes, the fixed path combining the final
two steps first reads as the corresponding original native path. -/
theorem rootedTotalCoefficientTower_rightPasting {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    let H := mixedTotalCoefficientChange E h.right
    let B := (rootedTotalCoefficient E names rep rep_eq kept data f).obj A
    let C := (rootedTotalCoefficient E names rep rep_eq kept data g).obj B
    let t := (rootedTotalCoefficientTower E names rep rep_eq kept data g h).hom.app B
    let t' := (rootedTotalCoefficientTower E names rep rep_eq kept data f (g ≫ h)).hom.app A
    (H.map ((rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).hom.app A) ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data h).hom.app C) ≫ t.val ≫ t'.val =
      (mixedTotalCoefficientComposition E g.right h.right).hom.app ((mixedTotalCoefficientChange E f.right).obj A.val) ≫
        (mixedTotalCoefficientComposition E f.right (g ≫ h).right).hom.app A.val ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ (g ≫ h))).hom.app A := by
  dsimp only
  let G := mixedTotalCoefficientChange E g.right
  let H := mixedTotalCoefficientChange E h.right
  let GH := mixedTotalCoefficientChange E (g ≫ h).right
  let B := (rootedTotalCoefficient E names rep rep_eq kept data f).obj A
  let C := (rootedTotalCoefficient E names rep rep_eq kept data g).obj B
  let rf := (rootedTotalCoefficientInclusion E names rep rep_eq kept data f).hom.app A
  let rg := (rootedTotalCoefficientInclusion E names rep rep_eq kept data g).hom.app B
  let rh := (rootedTotalCoefficientInclusion E names rep rep_eq kept data h).hom.app C
  let rgh := (rootedTotalCoefficientInclusion E names rep rep_eq kept data (g ≫ h)).hom.app B
  let t := (rootedTotalCoefficientTower E names rep rep_eq kept data g h).hom.app B
  let t' := (rootedTotalCoefficientTower E names rep rep_eq kept data f (g ≫ h)).hom.app A
  let n := (mixedTotalCoefficientComposition E g.right h.right).hom
  have gstep : (H.map rg ≫ rh) ≫ t.val = n.app B.val ≫ rgh :=
    rootedTotalCoefficientTower_square E names rep rep_eq kept data g h B
  have natural : H.map (G.map rf) ≫ n.app B.val =
      n.app ((mixedTotalCoefficientChange E f.right).obj A.val) ≫ GH.map rf :=
    n.naturality rf
  have fstep : (GH.map rf ≫ rgh) ≫ t'.val =
      (mixedTotalCoefficientComposition E f.right (g ≫ h).right).hom.app A.val ≫
        (rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ (g ≫ h))).hom.app A :=
    rootedTotalCoefficientTower_square E names rep rep_eq kept data f (g ≫ h) A
  change (H.map (G.map rf ≫ rg) ≫ rh) ≫ t.val ≫ t'.val = _
  calc
    _ = H.map (G.map rf) ≫ ((H.map rg ≫ rh) ≫ t.val) ≫ t'.val := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (H.map (G.map rf) ≫ n.app B.val) ≫ rgh ≫ t'.val := by
      rw [gstep]
      simp only [Category.assoc]
    _ = n.app ((mixedTotalCoefficientChange E f.right).obj A.val) ≫
        ((GH.map rf ≫ rgh) ≫ t'.val) := by
      rw [natural]
      simp only [Category.assoc]
    _ = _ := by rw [fstep]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
