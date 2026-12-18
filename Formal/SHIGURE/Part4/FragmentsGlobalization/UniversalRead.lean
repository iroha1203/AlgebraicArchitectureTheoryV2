import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOrigin

/-! # Reading the integral solution from a lift -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

/-- The integer coordinates read on all universal generators. -/
def entries (p : Lifts a) (n : ℕ) := component a (p.val (c n))

/-- Every lift is purely infinitesimal in each change coordinate. -/
theorem entry (p : Lifts a) (n : ℕ) :
    infinitesimal a (entries a p n) = p.val (c n) :=
  pure a ((lift_iff a _).mp p.property n)

/-- The coefficient equation holds for every lift of the zero point. -/
def read (p : Lifts a) : Protocol.Points a := by
  refine ⟨entries a p,fun n => injective a ?_⟩
  rw [← equation,entry,entry,← variable_value]
  exact (Protocol.algebraPoints y (Thick a) p.val).property n

/-- A solution supplies the entire dual-number point, including its
action on each of the fixed external parameters. -/
def liftPoint (x : Protocol.Points a) : Protocol.Points (algebraMap S (Thick a) ∘ y) :=
  ⟨fun n => infinitesimal a (x.val n),fun n =>
    (equation a _ _).trans ((congrArg _ (x.property n)).trans (variable_value a n).symm)⟩

/-- The algebra map associated to this lifted solution. -/
def realize (x : Protocol.Points a) : Lifts a := by
  refine ⟨(Protocol.algebraPoints y (Thick a)).symm (liftPoint a x), (lift_iff a _).mpr ?_⟩
  intro n
  let e := Protocol.algebraPoints y (Thick a)
  change reduce a ((e (e.symm (liftPoint a x))).val n) = 0
  rw [Equiv.apply_symm_apply]
  rfl

end SHIGURE.Universal
