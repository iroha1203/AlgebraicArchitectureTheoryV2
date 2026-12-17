import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Supports of dual witnesses in Theorem 11.8

## Implementation notes

Use the actual maps of the individual candidate spaces, which may
have different dimensions. The witness family is a set of supports,
so functionals yielding the same support impose just one condition.
-/

noncomputable section
namespace SHIGURE.Ariadne.Transversal
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)

/-- Theorem 11.8. The candidate names detected by one functional. -/
def support (f : Module.Dual k Q) : Set I :=
  {i | f.comp (B i) ≠ 0}

/-- Theorem 11.8. Supports of all functionals detecting the demand. -/
def witnesses : Set (Set I) :=
  {T | ∃ f : Module.Dual k Q, f o ≠ 0 ∧ support B f = T}

/-- The subsets meeting every member of the witness family. -/
def transversals (W : Set (Set I)) : Set (Set I) :=
  {S | ∀ T ∈ W, (S ∩ T).Nonempty}

/-- The sum of all permitted candidate images, as in Theorem 11.8. -/
abbrev total (S : Set I) : Submodule k Q :=
  ⨆ d ∈ S, LinearMap.range (B d)

end SHIGURE.Ariadne.Transversal
