import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDisk

/-! # Testing the extra summand of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split
open CategoryTheory CategoryTheory.Limits
universe a

variable (A : Type a) [AddCommGroup A] [Nontrivial A]

/-- For a nontrivial middle group the contractible summand is not a
zero complex. In particular a zero arrow could not give this splitting. -/
theorem disk_nonzero : (disk A).d 0 1 ≠ 0 := by
  rw [disk_d A 0]
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  intro h
  exact hx (congrArg (fun f : term A 0 ⟶ term A 1 => f x) h)

end SHIGURE.Ariadne.Subdivision.Split
