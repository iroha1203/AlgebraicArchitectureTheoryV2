import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # Automorphisms of the two-edge cycle in Example 11.16

## Implementation notes

Read both vertex translations of each actual arrow. Passing to its
edge displacement alone would identify every stabilizer with zero.
Diagonal translations by fixed vectors preserve both operations, so
the same inverse works even when the permission set is empty.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower CategoryTheory

variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)

/-- Example 11.16. The outward edge forces equal labels on an
automorphism, and the return edge forces their common value to be fixed. -/
private theorem diagonal_fixed (p : Pairs S) (z : Shifts T p p) :
    z.val.2 = z.val.1 ∧ z.val.1 ∈ Fixed T := by
  have h : z.val.2 = z.val.1 :=
    sub_eq_zero.mp (add_left_cancel (z.property.1.symm.trans (add_zero p.val.1).symm))
  have k : z.val.1 = T z.val.2 :=
    sub_eq_zero.mp (add_left_cancel (z.property.2.symm.trans (add_zero p.val.2).symm))
  exact ⟨h, (mem_fixed T _).mpr (k.trans (congrArg T h))⟩

/-- Example 11.16. A fixed vector acts by the same translation at both
vertices of any permitted pair. -/
private def stabilizerEquiv (p : Pairs S) : Shifts T p p ≃ Fixed T where
  toFun z := ⟨z.val.1, (diagonal_fixed T S p z).2⟩
  invFun v := ⟨(v.val, v.val), by rw [sub_self, add_zero],
    by rw [← (mem_fixed T v.val).mp v.property, sub_self, add_zero]⟩
  left_inv z := Subtype.ext (Prod.ext rfl (diagonal_fixed T S p z).1.symm)
  right_inv _ := rfl

/-- Example 11.16. The automorphism group of each repair is the additive
kernel of the return displacement map for every permission set. -/
def autEquiv (a : Repairs T S) : Aut a ≃* Multiplicative (Fixed T) where
  toEquiv := (Groupoid.isoEquivHom a a).trans ((moves T S a a).trans
    ((stabilizerEquiv T S (pairs T S a)).trans Multiplicative.ofAdd))
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hc : (moves T S a a (h.hom ≫ g.hom)).val.1 =
        (moves T S a a h.hom).val.1 + (moves T S a a g.hom).val.1 :=
      congrFun (move_comp (ops T) (ops T) cells (fun _ => 0) (aligned T)
        design S h.hom g.hom) Vertex.s
    exact hc.trans (add_comm _ _)

/-- Example 11.16 API. The initial vertex reads off the fixed vector. -/
theorem autEquiv_apply (a : Repairs T S) (g : Aut a) :
    (autEquiv T S a g).toAdd.val = (moves T S a a g.hom).val.1 := rfl

/-- Example 11.16 API. The inverse realizes the diagonal translation. -/
theorem autEquiv_symm_apply (a : Repairs T S) (v : Fixed T) :
    (moves T S a a ((autEquiv T S a).symm (Multiplicative.ofAdd v)).hom).val =
      (v.val, v.val) :=
  congrArg Subtype.val ((moves T S a a).apply_symm_apply
    ((stabilizerEquiv T S (pairs T S a)).symm v))

end SHIGURE.Ariadne.RoundTrip
