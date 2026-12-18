import Formal.SHIGURE.Part6.ObservationRevision.Doubling
import Formal.SHIGURE.Part6.ObservationRevision.Cokernel

/-! # The fixed cokernel in the integer example of §19.3

## Implementation notes

Write ℤ/2ℤ literally as the module quotient by the ideal (2).
There is one pivot residue and no free coordinate. Evaluation at
that pivot identifies the general obstruction with parity.
-/

namespace SHIGURE.Smith.Doubling

/-- Integer residues modulo the image of multiplication by two. -/
abbrev ModTwo := ℤ ⧸ (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ)

/-- Discard the empty block and read the only residue. -/
def single : form.Factors ≃ₗ[ℤ] ModTwo where
  toFun x := x.1 ⟨0, by decide⟩
  invFun z := (fun _ => z, 0)
  left_inv x := by
    apply Prod.ext
    · funext i
      have he : i = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst i
      rfl
    · funext i
      exact Fin.elim0 i
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same ℤ/2ℤ works for the three right-hand sides in §19.3. -/
noncomputable def coker : Coker twice ≃ₗ[ℤ] ModTwo :=
  form.cokerEquiv.trans single

/-- The class of an arbitrary right-hand side is precisely its parity. -/
theorem coker_mk (b : ℤ) :
    coker (Submodule.Quotient.mk (fun _ => b)) = (Ideal.span {(2 : ℤ)}).mkQ b := by
  rw [coker, LinearEquiv.trans_apply, Form.cokerEquiv_mk]
  exact residue b

end SHIGURE.Smith.Doubling
