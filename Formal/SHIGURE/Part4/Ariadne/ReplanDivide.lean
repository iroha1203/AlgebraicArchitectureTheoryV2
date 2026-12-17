import Formal.SHIGURE.Part4.Ariadne.ReplanSelect
import Formal.SHIGURE.Part4.Ariadne.PartitionEquivalence

/-! # Computing the two inputs of (11.9) in a different chart -/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (U : Closed K)
open Partition
variable (O : Set (Edge V)) [DecidablePred (· ∈ L.always)]
  [DecidablePred (· ∈ L.candidates)] [DecidablePred (· ∈ O)]
  (zero : ∀ x, R.A x) (hz : ∀ x, zero x = 0)

/-- Step 5 of Theorem 11.7. Compute both primitive inputs with the
decisions supplied by the layout and the finite outside test. -/
def divide (hz : ∀ x, zero x = 0) (a : Space.C1 k L.P U R) :
    Private k L O U R × Public k L O U R :=
  letI : DecidablePred (· ∈ internalEdges L O) := fun d =>
    inferInstanceAs (Decidable (d ∈ L.always ∧ d ∉ O))
  letI : DecidablePred (· ∈ publicEdges L O) := fun d =>
    inferInstanceAs (Decidable (d ∈ L.candidates ∨ (d ∈ L.always ∧ d ∈ O)))
  (select U zero (internalEdges L O) hz a, select U zero (publicEdges L O) hz a)

/-- Step 5. The finite support calculation implements the linear
decomposition used to generate the new chart in steps 1 and 4. -/
theorem divide_eq (a : Space.C1 k L.P U R) :
    divide U O zero hz a = split k L O U R a := by
  simp only [divide, select_eq]
  rfl

end SHIGURE.Ariadne.Replan
