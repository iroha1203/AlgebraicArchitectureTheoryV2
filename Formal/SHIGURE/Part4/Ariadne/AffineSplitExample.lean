import Formal.SHIGURE.Part4.Ariadne.AffineSplitLabels
import Formal.SHIGURE.Part4.Ariadne.AffineLawExample

/-! # A nonidentity factor of the identity in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory Subdivision
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

open CellExample

/-- On the actual pair of identity loops, translating by one and
undoing the translation is a factorization. Dropping the second
operation changes the reference loop over every field. -/
theorem split_unit (k : Type u) [Field k] :
    let f := shift k (1 : k)
    let e : Edge (Quiver.SingleObj Bool) := ⟨vertex, vertex, true⟩
    let F := factor (Sample.loops k) (Sample.loops k) e f f⁻¹ (inv_mul_cancel f)
    (show k ≃ᵃ[k] k from F.left ≫ F.right) = Sample.loops k e ∧
      (show k ≃ᵃ[k] k from F.left) ≠ Sample.loops k e ∧
      ∃ a : F.Mid, a ≠ 0 := by
  intro f e F
  let Q := midLabel (Sample.loops k) (Sample.loops k) e f f⁻¹ (inv_mul_cancel f)
  refine ⟨inv_mul_cancel f, ?_, Q.symm 1, ?_⟩
  · intro h
    have v := congrArg (fun g : k ≃ᵃ[k] k => g 0) h
    change (1 : k) + 0 = 0 at v
    exact one_ne_zero ((add_zero (1 : k)).symm.trans v)
  · intro h
    exact one_ne_zero ((Q.apply_symm_apply (1 : k)).symm.trans
      ((congrArg Q h).trans (map_zero Q)))

end SHIGURE.Ariadne.AffineTower
