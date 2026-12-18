import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # The countable free modules of Proposition 13.7

## Implementation notes

Use finitely supported coordinates so a single later stage suffices
for every element. The dual will instead have unrestricted sequences.
The coefficient ring is kept general for the cotangent presentation.
-/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z


/-- The free module on the stages, over either coefficient ring. -/
abbrev F (R : Type u) [CommRing R] := ℕ →₀ R

variable (R : Type u) [CommRing R]

/-- The generator for the nth stage. -/
def e (n : ℕ) : F R := Finsupp.single n 1

/-- The relation map on generators, with the sign of the extension resolution. -/
def b : F R →ₗ[R] F R :=
  Finsupp.lift _ R ℕ (fun n => e R n - (2 : R) • e R (n+1))

/-- The actual map on a generator. -/
theorem relation (n : ℕ) : b R (e R n) = e R n - (2 : R) • e R (n+1) := by
  simp [b,e]

/-- Both terms are free even though there are infinitely many generators. -/
theorem free : Module.Free R (F R) :=
  Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.refl R (ℕ →₀ R)))

end SHIGURE.Dyadic
