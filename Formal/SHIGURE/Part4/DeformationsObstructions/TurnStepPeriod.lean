import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepData

/-! # The exact period and distinct operations of the cyclic family -/

noncomputable section
namespace SHIGURE.Rotation
variable {m : ℕ}

/-- Exactly a multiple of the modulus gives the identity permutation. -/
theorem identity_iff (m n : ℕ) : step m ^ n = 1 ↔ m ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    simpa only [power,add_zero,Equiv.Perm.one_apply] using
      DFunLike.congr_fun h (0 : ZMod m)
  · intro h
    exact Equiv.ext fun x => by rw [power,h,zero_add,Equiv.Perm.one_apply]

/-- One full turn returns every value to its starting position. -/
theorem full (m : ℕ) : step m ^ m = 1 := (identity_iff m m).mpr (dvd_refl _)

/-- Already at zero one can distinguish all the indicated powers. -/
theorem distinct (m : ℕ) : Function.Injective fun i : Fin m => step m ^ i.val := by
  intro i j h
  have e := DFunLike.congr_fun h (0 : ZMod m)
  rw [power,power,add_zero,add_zero] at e
  apply Fin.ext
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
    using congrArg ZMod.val e

/-- The closing edge of the four-cycle is nontrivial for every permitted modulus. -/
theorem step_ne_one (hm : 2 ≤ m) : step m ≠ 1 := by
  rw [← pow_one (step m),Ne,identity_iff]
  exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 1) h; omega

end SHIGURE.Rotation
