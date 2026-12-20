import Formal.SHIGURE.Part6.RepairObservation.Conservation.Equation
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Field
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank

/-! # Optimal decision cost and the dimension sum in Theorem 21.17

## Implementation notes

The full input type is already the image of the full differential.
Consequently all of that type is admissible, and the menu consists of
all linear functionals on it. The count is the adaptive worst execution
length. The zero defect supplies the reference run in Theorem 21.6.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open Module Query.Decision Correction

section Full
variable {k V A W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W] (E : Correction k V A W)

/-- The full scalar menu at unit cost, without prior observations. -/
def unrestricted : ℕ∞ :=
  adaptiveCount (ask (Set.univ : Set V) (fun q : Dual k V => q)) (fun v => E.Decision v.val)

/-- Theorem 21.6 and (21.13) when zero is a feasible input. -/
theorem unrestricted_eq [FiniteDimensional k V] (h : E.Solvable 0) :
    unrestricted E = finrank k E.direction.range := by
  have shape : ∀ x : (Set.univ : Set V), ∀ v : V,
      v ∈ (Set.univ : Set V) ↔ v - x.val ∈ (⊤ : Submodule k V) :=
    fun _ _ => iff_of_true trivial Submodule.mem_top
  exact (E.decision_count (x := ⟨0, trivial⟩) (fun q : Dual k V => q) shape h).trans
    (minCount_dual_top E.direction)

end Full

open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The optimal adaptive count m_dec for a promised unknown defect. -/
def decisionCount : ℕ∞ := unrestricted (equation L S k lin)

/-- The decision direction sees exactly the whole residual defect space. -/
theorem decision_rank :
    finrank k (equation L S k lin).direction.range = finrank k (Obstruction L S k lin) :=
  (equation_direction L S k lin).finrank_eq.trans
    (LinearEquiv.ofTop _ (decision_range L S k lin)).finrank_eq

variable [FiniteDimensional k (edges L (R := R) k Set.univ)]

/-- Theorem 21.17. The optimal worst-case number of linear evaluations
equals the dimension of the smaller-image quotient, including for adaptive rules. -/
theorem decision_count :
    decisionCount L S k lin = finrank k (Obstruction L S k lin) :=
  (unrestricted_eq (equation L S k lin) (equation_solvable_zero L S k lin)).trans
    (congrArg Nat.cast (decision_rank L S k lin))

/-- The dimension law with the actual adaptive count in the third position. -/
theorem conservation (H : Frame K R) [Fintype (Frozen L S)] :
    (finrank k (Parameters L S k lin) : ℕ∞) +
      ↑(finrank k (classes L H k lin Set.univ) - finrank k (classes L H k lin S)) +
      decisionCount L S k lin = ↑(∑ e : Frozen L S, finrank k (R.A e.val.val.2.1)) := by
  rw [decision_count, ← Nat.cast_add, ← Nat.cast_add, dimension L S H k lin]

end SHIGURE.Ariadne.Conservation
