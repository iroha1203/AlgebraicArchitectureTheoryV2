import Formal.SHIGURE.Part4.Ariadne.PathSeamOverlap

/-! # The overlap is the classifying groupoid of the additive field in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- Reading a composite gives the sum in traversal order. -/
theorem seam_comp {a b c : Shared} (f : a ⟶ b) (g : b ⟶ c) :
    seamHom a c (f ≫ g) = seamHom a b f + seamHom b c g := by
  change ((kernel F F).symm ((f ≫ g).app joint)).toAdd = _
  rw [LocalReident.comp_app, map_mul]
  exact add_comm (seamHom b c g) (seamHom a b f)

/-- At the unique shared object the automorphism group is the
entire additive group, with no constraint from either endpoint. -/
def seamAut (a : Shared) : Aut a ≃* Multiplicative F where
  toFun f := Multiplicative.ofAdd (seamHom a a f.hom)
  invFun t := asIso ((seamHom a a).symm t.toAdd)
  left_inv f := Aut.ext ((seamHom a a).symm_apply_apply _)
  right_inv t := congrArg Multiplicative.ofAdd ((seamHom a a).apply_symm_apply t.toAdd)
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    change seamHom a a (g.hom ≫ f.hom) = seamHom a a f.hom + seamHom a a g.hom
    rw [seam_comp, add_comm]

/-- The identity of any actual shared object reads as zero. -/
theorem seam_id (a : Shared) : seamHom a a (𝟙 a) = 0 :=
  congrArg Multiplicative.toAdd (map_one (seamAut a))

end SHIGURE.Ariadne.TwoStep
