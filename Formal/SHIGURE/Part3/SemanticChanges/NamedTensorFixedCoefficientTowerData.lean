import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # The actual data tower of the rooted coefficient action -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- Both composites of the native tensor tower give the same data map. -/
private theorem fixedDataComposition_three {S T U : CommAlgCat.{u} k}
    (a : R ⟶ S) (b : S ⟶ T) (c : T ⟶ U) :
    (fixedDataChange c).map (fixedDataComposition a b data).hom ≫
        (fixedDataComposition (a ≫ b) c data).hom =
      (fixedDataComposition b c ((fixedDataChange a).obj data)).hom ≫
        (fixedDataComposition a (b ≫ c) data).hom := by
  letI : Algebra R S := a.hom.toRingHom.toAlgebra
  letI : Algebra S T := b.hom.toRingHom.toAlgebra
  letI : Algebra T U := c.hom.toRingHom.toAlgebra
  letI : Algebra R T := (a ≫ b).hom.toRingHom.toAlgebra
  letI : Algebra S U := (b ≫ c).hom.toRingHom.toAlgebra
  letI : Algebra R U := (a ≫ (b ≫ c)).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  exact structureScalarTower_three (k := R) (R := S) (S := T) (T := U) data

/-- For every composable pair, the two rooted comparisons compose to the
original tower followed by the comparison of the composite arrow. -/
theorem rootedDataMap_comp {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    (fixedDataChange g.right).map (rootedDataMap data f).hom ≫
        (rootedDataMap data g).hom =
      (fixedDataComposition f.right g.right (rootedData data S)).hom ≫
        (rootedDataMap data (f ≫ g)).hom := by
  let F := fixedDataChange (K := K) g.right
  let M (a : R ⟶ T.right) := (fixedDataChange a).obj data
  let N (a : R ⟶ T.right) := (fixedDataChange (a ≫ g.right)).obj data
  let Q (a : R ⟶ U.right) := (fixedDataChange a).obj data
  have cast_naturality :
      F.map (eqToHom (congrArg M (Under.w f))) ≫
          (fixedDataComposition T.hom g.right data).hom =
        (fixedDataComposition (S.hom ≫ f.right) g.right data).hom ≫
          eqToHom (congrArg N (Under.w f)) := by
    rw [eqToHom_map]
    exact (eqToHom_naturality (f := fun a => F.obj (M a)) (g := N)
      (fun a => (fixedDataComposition a g.right data).hom) (Under.w f)).symm
  have cast_comp :
      eqToHom (congrArg N (Under.w f)) ≫ eqToHom (congrArg Q (Under.w g)) =
        eqToHom (congrArg Q (Under.w (f ≫ g))) :=
    eqToHom_trans _ _
  change F.map ((fixedDataComposition S.hom f.right data).hom ≫
      eqToHom (congrArg M (Under.w f))) ≫
        ((fixedDataComposition T.hom g.right data).hom ≫
          eqToHom (congrArg Q (Under.w g))) =
      (fixedDataComposition f.right g.right (rootedData data S)).hom ≫
        ((fixedDataComposition S.hom (f ≫ g).right data).hom ≫
          eqToHom (congrArg Q (Under.w (f ≫ g))))
  rw [Functor.map_comp, Category.assoc,
    ← Category.assoc (F.map (eqToHom (congrArg M (Under.w f)))), cast_naturality]
  simp only [Category.assoc]
  refine (congrArg (fun h => F.map (fixedDataComposition S.hom f.right data).hom ≫
    (fixedDataComposition (S.hom ≫ f.right) g.right data).hom ≫ h) cast_comp).trans ?_
  simpa only [Category.assoc] using congrArg
    (fun h => h ≫ eqToHom (congrArg Q (Under.w (f ≫ g))))
    (fixedDataComposition_three data S.hom f.right g.right)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
