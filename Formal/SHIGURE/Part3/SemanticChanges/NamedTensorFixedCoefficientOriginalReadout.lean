import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientReductReadout

/-! # Read rooted scalar comparisons on the original model through its native isomorphism -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K) (names : Subsignature K P.signature)

/-- Transport the rooted unit readout through the given actual native model iso on the whole reduct. -/
theorem rootedCoefficientUnit_original_reduct (S : Under R)
    (X : FixedModels names S.right (rootedData data S)) {M : Models P S.right} (e : X.val ≅ M) :
    (fixedReduct names S.right).map
        ((coefficientChange P (𝟙 S.right)).map e.inv ≫
          (rootedCoefficientInclusion data names (𝟙 S)).hom.app X ≫
          ((rootedCoefficientUnit data names S).hom.app X).val ≫ e.hom) =
      (fixedReduct names S.right).map ((modelScalarUnit P S.right).hom.app M) := by
  let p := fixedReduct names S.right
  let F := coefficientChange P (𝟙 S.right)
  let a := (rootedCoefficientInclusion data names (𝟙 S)).hom.app X
  let b := ((rootedCoefficientUnit data names S).hom.app X).val
  let u := (modelScalarUnit P S.right).hom
  have whole : p.map (a ≫ b) = p.map (u.app X.val) :=
    rootedCoefficientUnit_reduct data names S X
  change p.map (F.map e.inv ≫ a ≫ b ≫ e.hom) = p.map (u.app M)
  calc
    _ = p.map (F.map e.inv) ≫ p.map (a ≫ b) ≫ p.map e.hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = p.map (F.map e.inv ≫ u.app X.val ≫ e.hom) := by
      rw [whole]
      simp only [Functor.map_comp]
    _ = _ := congrArg p.map (u.naturality_1 e)

/-- Remove both refixes and read the rooted tower on the original model through its native isomorphism. -/
theorem rootedCoefficientTower_original_reduct {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (X : FixedModels names S.right (rootedData data S)) {M : Models P S.right} (e : X.val ≅ M) :
    (fixedReduct names U.right).map
        ((coefficientChange P f.right ⋙ coefficientChange P g.right).map e.inv ≫
          (rootedCoefficientIteratedInclusion data names f g).hom.app X ≫
          ((rootedCoefficientTower data names f g).hom.app X).val ≫
          (rootedCoefficientInclusion data names (f ≫ g)).inv.app X ≫
          (coefficientChange P (f ≫ g).right).map e.hom) =
      (fixedReduct names U.right).map ((modelScalarTower P f.right g.right).hom.app M) := by
  let p := fixedReduct names U.right
  let F := coefficientChange P f.right ⋙ coefficientChange P g.right
  let G := coefficientChange P (f ≫ g).right
  let a := (rootedCoefficientIteratedInclusion data names f g).hom.app X
  let b := ((rootedCoefficientTower data names f g).hom.app X).val
  let r := (rootedCoefficientInclusion data names (f ≫ g)).app X
  let t := (modelScalarTower P f.right g.right).hom
  have square : a ≫ b = t.app X.val ≫ r.hom := rootedCoefficientTower_square data names f g X
  have whole : a ≫ b ≫ r.inv = t.app X.val := by
    rw [← Category.assoc, square, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change p.map (F.map e.inv ≫ a ≫ b ≫ r.inv ≫ G.map e.hom) = p.map (t.app M)
  calc
    _ = p.map (F.map e.inv ≫ (a ≫ b ≫ r.inv) ≫ G.map e.hom) := by
      simp only [Category.assoc]
    _ = _ := by
      rw [whole]
      exact congrArg p.map (t.naturality_1 e)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
