import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInsert

/-! # Specializing the full solution set in Theorem 11.11

## Implementation notes

The last public coordinate records the parameter. Taking its fiber
retains both edge assignments, so permission tests can use the original
public coordinates. A dependent sum over the admissible set collects
all evaluations without choosing a point in a possibly empty set.
-/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (p : P)

/-- Theorem 11.11. At any ambient parameter, placing a solution in
the generated system gives exactly the fiber over that parameter. -/
def solutionSliceEquiv :
    Fiber.Solution (atValue S M p) ≃
      {a : Fiber.Solution (generate S M) // a.val.2.2 = p} where
  toFun a := ⟨place S M p a, rfl⟩
  invFun a := by
    refine ⟨(a.val.val.1, a.val.val.2.1), (equation_iff S M p _ _).mp ?_⟩
    exact (congrArg (fun t => (generate S M).equation
      (a.val.val.1, a.val.val.2.1, t)) a.property.symm).trans a.val.property
  left_inv _ := rfl
  right_inv a := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl a.property.symm)))

/-- Theorem 11.11. Restricting the generated equation to the admissible
set keeps every solution at every allowed parameter, even for an empty set. -/
def admissibleSolutionEquiv (admissible : Set P) :
    (Σ p : admissible, Fiber.Solution (atValue S M p.val)) ≃
      {a : Fiber.Solution (generate S M) // a.val.2.2 ∈ admissible} where
  toFun a := ⟨place S M a.1.val a.2, a.1.property⟩
  invFun a :=
    ⟨⟨a.val.val.2.2, a.property⟩,
      (solutionSliceEquiv S M a.val.val.2.2).symm ⟨a.val, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The private equation in Theorem 11.11 is solvable at a fixed
public value precisely when that pair passes the symbolic quotient test. -/
theorem exists_private_iff (z : Z) :
    (∃ x, S.D x + S.F z = S.r + M p) ↔ (z, p) ∈ relation (generate S M) := by
  rw [relation_iff, mem_iff]
  change _ ↔ ∃ x, S.D x = S.r + M p - S.F z
  exact exists_congr fun _ => eq_sub_iff_add_eq.symm

/-- Theorem 11.11. Any permission or matching test on the public
assignment may be imposed before or after evaluating the parameter. -/
theorem solvable_with_iff (allowed : Z → Prop) :
    (∃ a : Fiber.Solution (atValue S M p), allowed a.val.2) ↔
      ∃ z, allowed z ∧ (z, p) ∈ relation (generate S M) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val.2, ha, (exists_private_iff S M p _).mp ⟨a.val.1, a.property⟩⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hx⟩ := (exists_private_iff S M p z).mpr h
    exact ⟨⟨(x, z), hx⟩, hz⟩

/-- Unrestricted existence in Theorem 11.11 follows by accepting
every public assignment in the permission test. -/
theorem solvable_iff :
    Nonempty (Fiber.Solution (atValue S M p)) ↔
      ∃ z, (z, p) ∈ relation (generate S M) := by
  simpa only [exists_true_iff_nonempty, true_and] using solvable_with_iff S M p (fun _ => True)

end SHIGURE.Ariadne.Symbolic
