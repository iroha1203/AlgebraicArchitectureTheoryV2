import Formal.SHIGURE.Part6.RepairObservation.Conservation.Filtration
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! # Addition of the three dimensions in Theorem 21.17

## Implementation notes

Rank-nullity is used for the two actual submodules in the frozen quotient.
The difference of cohomology dimensions uses injectivity of the native
scope inclusion, independently of any size formula for correction fibers.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (U G Z : Submodule k V) [FiniteDimensional k V]

/-- Sum of the dimensions of the three successive quotients. -/
theorem filtration_dimension (h : G ≤ Z) :
    finrank k (layer U G) + finrank k (middle U G Z) + finrank k (last U Z) =
      finrank k (V ⧸ U) := by
  have e := Submodule.comapSubtypeEquivOfLe (filtration U G Z h).2.1
  rw [← e.finrank_eq, add_comm _ (finrank k (middle U G Z))]
  exact (congrArg (· + finrank k (last U Z))
    (firstInSecond U G Z).finrank_quotient_add_finrank).trans
      ((add_comm _ _).trans (layer U Z).finrank_quotient_add_finrank)

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]

/-- Injectivity makes the dimension of the cohomology quotient the stated difference. -/
theorem quotient_dimension [FiniteDimensional k A] (j : B →ₗ[k] A) (hj : Function.Injective j) :
    finrank k (A ⧸ j.range) = finrank k A - finrank k B := by
  rw [← j.range.finrank_quotient_add_finrank,
    ← (LinearEquiv.ofInjective j hj).finrank_eq, Nat.add_sub_cancel]

/-- Sum law after identifying the parameters, cohomology, defect and frozen coordinates. -/
theorem sum [FiniteDimensional k A] {P Q T : Type*}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup T] [Module k P] [Module k Q] [Module k T]
    (h : G ≤ Z) (j : B →ₗ[k] A) (hj : Function.Injective j)
    (param : P ≃ₗ[k] layer U G) (classes : middle U G Z ≃ₗ[k] (A ⧸ j.range))
    (test : last U Z ≃ₗ[k] Q) (frozen : (V ⧸ U) ≃ₗ[k] T) :
    finrank k P + (finrank k A - finrank k B) + finrank k Q = finrank k T := by
  rw [param.finrank_eq, ← quotient_dimension j hj, ← classes.finrank_eq,
    ← test.finrank_eq, ← frozen.finrank_eq]
  exact filtration_dimension U G Z h

end SHIGURE.Ariadne.Conservation
