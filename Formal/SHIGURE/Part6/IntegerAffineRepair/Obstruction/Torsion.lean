import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Quotient

/-! # An integer cokernel with a nonzero free part

Example 21.26, second case.

## Implementation notes

The displayed column matrix already has positive diagonal form. We
keep the two original row coordinates and equip its actual cokernel
with the explicit isomorphism to the residue and integer factors. This
also exhibits an obstruction whose free component is nonzero.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Torsion

open Matrix Smith

/-- The correction matrix of the second case of Example 21.26. -/
def D : Mat ℤ 2 1 := Matrix.of fun i _ => if i = 0 then 2 else 0

/-- The original right-hand side maps to its first coordinate modulo
two together with the entire second coordinate. -/
def obstruction : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ℤ :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun b => ((b 0 : ZMod 2), b 1)) (by
      intro a b
      exact Prod.ext (Int.cast_add _ _) rfl)

/-- A representative of any pair of obstruction coordinates. -/
def rep (g : ZMod 2 × ℤ) (i : Fin 2) : ℤ :=
  if i = 0 then ZMod.cast g.1 else g.2

/-- Both components of this cokernel can vary independently. -/
theorem obstruction_rep (g : ZMod 2 × ℤ) : obstruction (rep g) = g :=
  Prod.ext (ZMod.intCast_zmod_cast g.1) rfl

/-- The two original equations in the displayed integer basis. -/
theorem equation_iff (h : Fin 1 → ℤ) (b : Fin 2 → ℤ) :
    D *ᵥ h = b ↔ 2 * h 0 = b 0 ∧ 0 = b 1 := by
  have hc : ∀ i, (D *ᵥ h) i = (if i = 0 then 2 else 0) * h 0 := by
    intro i
    simp [D, Matrix.mulVec, dotProduct]
  constructor
  · intro he
    exact ⟨(hc 0).symm.trans (congrFun he 0), (zero_mul (h 0)).symm.trans
      ((hc 1).symm.trans (congrFun he 1))⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    by_cases hi : i = 0
    · subst i
      exact (hc 0).trans h₀
    · have hi₁ : i = 1 := by omega
      subst i
      exact (hc 1).trans ((zero_mul _).trans h₁)

/-- The two-row problem has exactly one divisibility and one free test. -/
theorem feasible_iff (b : Fin 2 → ℤ) :
    (∃ h, D *ᵥ h = b) ↔ (b 0 : ZMod 2) = 0 ∧ b 1 = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨h₀, h₁⟩ := (equation_iff h b).mp he
    exact ⟨⟨h 0, h₀.symm⟩, h₁.symm⟩
  · rintro ⟨⟨z, hz⟩, h₁⟩
    exact ⟨fun _ => z, (equation_iff _ _).mpr ⟨hz.symm, h₁.symm⟩⟩

/-- The kernel is the integer image of the specified matrix. -/
theorem obstruction_kernel : LinearMap.ker obstruction = LinearMap.range D.mulVecLin := by
  ext b
  change obstruction b = 0 ↔ ∃ h, D *ᵥ h = b
  rw [feasible_iff]
  exact Prod.ext_iff

/-- Example 21.26. The cokernel of the original column is the direct sum
of a cyclic group of order two and one infinite cyclic group. -/
def split : Cokernel D ≃ₗ[ℤ] ZMod 2 × ℤ :=
  equivOfSection D obstruction rep obstruction_kernel obstruction_rep

/-- The isomorphism computes both specified coordinates on quotient classes. -/
theorem split_mk (b : Fin 2 → ℤ) :
    split (Submodule.Quotient.mk b) = ((b 0 : ZMod 2), b 1) := rfl

/-- The free projection on the cokernel is nonzero. -/
theorem free_nonzero : ∃ c : Cokernel D, (split c).2 ≠ 0 :=
  ⟨split.symm (0, 1), by rw [LinearEquiv.apply_symm_apply]; exact one_ne_zero⟩

end SHIGURE.IntegerAffineRepair.Obstruction.Torsion
