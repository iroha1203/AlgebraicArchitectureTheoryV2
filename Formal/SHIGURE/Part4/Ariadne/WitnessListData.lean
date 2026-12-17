import Formal.SHIGURE.Part4.Ariadne.TransversalCriterion
import Mathlib.Data.Fintype.Powerset

/-! # Finite enumeration of the dual obstruction supports in Theorem 11.8

## Implementation notes

A scope is a finite subset of the original candidate type. Generate
all scopes without field operations. Over a finite field enumerate
the functionals themselves, retaining distinct functionals even if
they detect the same candidate set.
-/

namespace SHIGURE.Ariadne.WitnessList
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)
  [Fintype I] [DecidableEq I] [DecidableEq k] [∀ d, Fintype (A d)]
  [Fintype (Module.Dual k Q)]

/-- The powerset lists every permission set on the finite presentation. -/
def scopes (I : Type v) [Fintype I] : Finset (Finset I) := Finset.univ.powerset

/-- Enumerate every dual vector detecting the demand. -/
def vectors : Finset (Module.Dual k Q) :=
  Finset.univ.filter fun f => f o ≠ 0

/-- Theorem 11.8. Test every entry of each finite candidate space. -/
def mark (f : Module.Dual k Q) : Finset I :=
  Finset.univ.filter fun d => ∃ a, f (B d a) ≠ 0

/-- Collapse duplicate supports only after recording all witnesses. -/
def supports : Finset (Finset I) :=
  (vectors o).image (mark B)

/-- Enumerate the scopes meeting every computed support. -/
def passing : Finset (Finset I) :=
  (scopes I).filter fun S => ∀ T ∈ supports B o, ∃ d ∈ S, d ∈ T

/-- Retain all inclusion-minimal passing scopes. -/
def minimal : Finset (Finset I) :=
  (passing B o).filter fun S => ∀ T ∈ passing B o, T ⊆ S → S ⊆ T

end SHIGURE.Ariadne.WitnessList
