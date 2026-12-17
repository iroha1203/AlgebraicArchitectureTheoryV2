import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finite.Card

/-! # Finite coordinates over the ground ring of Section 12.4

## Implementation notes

The finite sigma types of named cells and basis entries can live in
a higher universe than the algebra. Reindexing by a lifted Fin keeps both
polynomial and quotient rings in the same universe as the ground
ring for Theorem 12.2. The maps below retain the named coordinates.
-/

noncomputable section
namespace SHIGURE.AffineReduction
universe u v w t
namespace Chart
variable (k : Type u) [CommRing k] (I : Type w) [Finite I]

/-- Number the variables without changing the universe of the ground ring. -/
abbrev Poly := MvPolynomial (ULift.{u} (Fin (Nat.card I))) k

/-- An indeterminate with its original cell and coordinate name. -/
def variableAt (i : I) : Poly k I := MvPolynomial.X ⟨Finite.equivFin I i⟩

variable {I} {T : Type v} [CommRing T] [Algebra k T]

/-- Evaluate at an assignment indexed by the original names. -/
def substitute (x : I → T) : Poly k I →ₐ[k] T :=
  MvPolynomial.aeval (fun j => x ((Finite.equivFin I).symm j.down))

/-- Every named coordinate recovers its assigned value. -/
theorem substitute_apply (x : I → T) (i : I) :
    substitute k x (variableAt k I i) = x i := by
  rw [substitute,variableAt,MvPolynomial.aeval_X,Equiv.symm_apply_apply]

/-- There are no unnamed coefficients to specify. -/
theorem determined (f g : Poly k I →ₐ[k] T)
    (h : ∀ i, f (variableAt k I i) = g (variableAt k I i)) : f = g := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j⟩
  obtain ⟨i,rfl⟩ := (Finite.equivFin I).surjective j
  exact h i

end Chart

end SHIGURE.AffineReduction
