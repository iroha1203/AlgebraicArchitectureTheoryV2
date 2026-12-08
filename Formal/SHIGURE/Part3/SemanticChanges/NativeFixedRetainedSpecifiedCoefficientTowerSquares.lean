import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientAction

/-! # The specified tower square on the whole underlying diagrams -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory

/-- Paste the model and shared datum squares along their local scalar composition. -/
theorem reduct_tower_of_local_squares {C : Type*} [Category C]
    {Miter Mdirect Diter Ddirect Liter Ldirect : C}
    (model : Miter ⟶ Mdirect) (datum : Diter ⟶ Ddirect) (localMap : Liter ⟶ Ldirect)
    (modelLocalIter : Miter = Liter) (modelLocalDirect : Mdirect = Ldirect)
    (modelDatumIter : Miter = Diter) (modelDatumDirect : Mdirect = Ddirect)
    (datumLocalIter : Diter = Liter) (datumLocalDirect : Ddirect = Ldirect)
    (core : model ≫ eqToHom modelLocalDirect = eqToHom modelLocalIter ≫ localMap)
    (free : datum ≫ eqToHom datumLocalDirect = eqToHom datumLocalIter ≫ localMap) :
    model ≫ eqToHom modelDatumDirect = eqToHom modelDatumIter ≫ datum := by
  apply (cancel_mono (eqToHom datumLocalDirect)).1
  calc
    _ = model ≫ eqToHom modelLocalDirect := by simp only [Category.assoc, eqToHom_trans]
    _ = eqToHom modelLocalIter ≫ localMap := core
    _ = _ := by
      rw [Category.assoc, free]
      simp only [← Category.assoc, eqToHom_trans]

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

/-- The original admitted square, after applying the inclusion of the native diagram category. -/
theorem fixed_coefficient_tower_underlying_square (names : Subsignature K P.signature)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : AdmissibleDiagrams R K) (X : AdmissibleFixedModels (P := P) names R data) :
    let Xb := (fixedCoefficientChange (P := P) names b data).obj X
    let Xbc := (fixedCoefficientChange (P := P) names c ((admissibleDataChange b).obj data)).obj Xb
    let Xdirect := (fixedCoefficientChange (P := P) names (b ≫ c) data).obj X
    (fixedReduct (P := P) names T).map ((scalarTower P b c).hom.app X.val) ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj Xdirect.property) =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj Xbc.property) ≫
        (admissibleDataComposition b c data).hom.hom := by
  have raw := congrArg (fun h => h.hom)
    (fixed_coefficient_tower_reduct_square (P := P) names b c data X)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] using raw

end SHIGURE.SemanticChanges.TensorTheory.Specified
