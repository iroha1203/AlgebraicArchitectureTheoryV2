import Formal.SHIGURE.Part4.Ariadne.FiberStandardCoordinates

/-! # Both projections of the standard differential for Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

variable {F G : CochainComplex Ab.{u} ℤ} (φ : F ⟶ G)

/-- In target-first coordinates the off-diagonal entry is positive. -/
theorem coords_d (m : ℤ) (x : (mappingCone φ).X m) :
    coords φ (m+1) ((mappingCone φ).d m (m+1) x) =
      (G.d m (m+1) (coords φ m x).1 + φ.f (m+1) (coords φ m x).2,
        -F.d (m+1) (m+1+1) (coords φ m x).2) := by
  apply Prod.ext
  · have h := ConcreteCategory.congr_hom (mappingCone.d_snd_v φ m (m+1) rfl) x
    simpa only [coords, AddEquiv.coe_mk, AddCommGrpCat.comp_apply, AddCommGrpCat.hom_add,
      AddMonoidHom.add_apply, add_comm] using h
  · have h := ConcreteCategory.congr_hom
      (mappingCone.d_fst_v φ m (m+1) (m+1+1) rfl rfl) x
    simpa only [coords, AddEquiv.coe_mk, AddCommGrpCat.comp_apply, AddCommGrpCat.hom_neg,
      AddMonoidHom.neg_apply, map_neg] using h

end SHIGURE.Ariadne.Recovery.Cone
