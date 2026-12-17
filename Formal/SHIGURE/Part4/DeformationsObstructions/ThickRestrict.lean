import Mathlib.Logic.Equiv.Defs

/-! # Restrict an equivalence first by permissions, then by equations (Section 12.4) -/

namespace SHIGURE.AffineReduction

/-- Keep the original source subtype, with its proof of membership available
when stating the equation. On the target use two tests on the original maps. -/
def restrictEquiv {X Y : Type*} (e : X ≃ Y) (p : X → Prop) (q : Subtype p → Prop)
    (u v : Y → Prop) (a : ∀ x, u (e x) ↔ p x) (b : ∀ x, v (e x.val) ↔ q x) :
    Subtype q ≃ {y // u y ∧ v y} where
  toFun x := ⟨e x.val.val,(a _).mpr x.val.property,(b _).mpr x.property⟩
  invFun y := by
    let x : Subtype p := ⟨e.symm y.val,(a _).mp (by rw [e.apply_symm_apply]; exact y.property.1)⟩
    refine ⟨x,(b x).mp ?_⟩
    change v (e (e.symm y.val))
    rw [e.apply_symm_apply]
    exact y.property.2
  left_inv x := Subtype.ext (Subtype.ext (e.symm_apply_apply _))
  right_inv y := Subtype.ext (e.apply_symm_apply _)

end SHIGURE.AffineReduction
