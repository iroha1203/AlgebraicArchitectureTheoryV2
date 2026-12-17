import Formal.SHIGURE.Part4.Ariadne.FiberConeComplex
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-! # Standard coordinates for Theorem 11.21

## Implementation notes

The coordinate complex makes the element equations for a lift and its
reidentifications literal, omitting zero summands below degree zero.
We compare it to the standard cone in all degrees, starting with the
biproduct projections in the opposite order to mathlib's convention.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

variable {F G : CochainComplex Ab.{u} ℤ} (φ : F ⟶ G)
/-- Read the target first and the shifted source second in Theorem 11.21. -/
def coords (m : ℤ) :
    (mappingCone φ).X m ≃+ G.X m × F.X (m + 1) where
  toFun z := ((mappingCone.snd φ).v m m (by simp) z,
    (mappingCone.fst φ).1.v m (m+1) rfl z)
  invFun p := (mappingCone.inr φ).f m p.1 +
    (mappingCone.inl φ).v (m+1) m (by simp) p.2
  left_inv z := by
    have h := congrArg (fun f : (mappingCone φ).X m ⟶ (mappingCone φ).X m => f z)
      (mappingCone.id_X φ m (m+1) rfl)
    simpa only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, add_comm] using h
  right_inv p := by
    apply Prod.ext <;> dsimp only <;>
      simp only [map_add, ← AddCommGrpCat.comp_apply, mappingCone.inl_v_snd_v,
        mappingCone.inl_v_fst_v, mappingCone.inr_f_snd_v, mappingCone.inr_f_fst_v,
        AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, AddCommGrpCat.id_apply, zero_add, add_zero]
  map_add' x y := by ext <;> simp

end SHIGURE.Ariadne.Recovery.Cone
