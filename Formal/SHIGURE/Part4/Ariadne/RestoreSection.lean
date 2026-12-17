import Formal.SHIGURE.Part4.Ariadne.RestoreData

/-! # All lifts of the residual in Theorem 11.8

## Implementation notes

The quotient equation places the residual in the range of the map on
always allowed edges. Using a section on this range avoids extending
the section to the entire face space. Translation by the chosen lift
gives an equivalence of types since the fiber can lie away from zero.
-/

noncomputable section
namespace SHIGURE.Ariadne.Restore
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (f : scope k L R ∅ →ₗ[k] G2 k L.P R)
  (s : Blocks.Section (k := k) (X := scope k L R ∅) (V := G2 k L.P R) f)
  (v : G2 k L.P R) (hv : v ∈ LinearMap.range f)

/-- Theorem 11.8. Once the residual lies in the image, each kernel vector
determines a unique lift and every lift has a unique kernel coordinate. -/
def sectionEquiv : LinearMap.ker f ≃ {x : scope k L R ∅ // f x = v} where
  toFun z := ⟨s.lift ⟨v, hv⟩ + z.val, by
    have hz : f z.val = 0 := LinearMap.mem_ker.mp z.property
    rw [map_add, s.right, hz, add_zero]⟩
  invFun x := ⟨x.val - s.lift ⟨v, hv⟩, by
    apply LinearMap.mem_ker.mpr
    rw [map_sub f x.val (s.lift ⟨v, hv⟩), s.right]
    exact sub_eq_zero.mpr x.property⟩
  left_inv z := by
    apply Subtype.ext
    change s.lift ⟨v, hv⟩ + z.val - s.lift ⟨v, hv⟩ = z.val
    exact add_sub_cancel_left (s.lift ⟨v, hv⟩) z.val
  right_inv x := by
    apply Subtype.ext
    change s.lift ⟨v, hv⟩ + (x.val - s.lift ⟨v, hv⟩) = x.val
    exact (add_comm _ _).trans (sub_add_cancel x.val (s.lift ⟨v, hv⟩))

/-- Theorem 11.8. Read the always allowed component from the kernel
coordinate using the section at the residual. -/
theorem sectionEquiv_apply_val (z : LinearMap.ker f) :
    (sectionEquiv k L R f s v hv z).val = s.lift ⟨v, hv⟩ + z.val := rfl

/-- Theorem 11.8. Recover the kernel coordinate of any lift by
subtracting the same section value used for reconstruction. -/
theorem sectionEquiv_symm_apply_val (x : {x : scope k L R ∅ // f x = v}) :
    ((sectionEquiv k L R f s v hv).symm x).val = x.val - s.lift ⟨v, hv⟩ := rfl

end SHIGURE.Ariadne.Restore
