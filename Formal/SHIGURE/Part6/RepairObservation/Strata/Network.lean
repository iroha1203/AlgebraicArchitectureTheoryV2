import Formal.SHIGURE.Part6.RepairObservation.Regular.Point
import Formal.SHIGURE.Part6.RepairObservation.Regular.Restore
import Formal.SHIGURE.Part6.RepairObservation.Strata.Problem

/-! # The observations and answers of the primitive repair network

## Implementation notes

Starting from the given rows of primitive operation evaluations, form
questions returning arbitrary blocks of these rows. Their evaluations
are computed on the known input itself. The accepted numerical output
is checked against every face law, and the decision and failure outputs
are checked against the original repair type of Chapter 11.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data

open Matrix Network RepairCharts Query Query.Decision
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R I N A Ω J : Type*} {D : J → Type*} [CommRing R]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (M : Data R I N A Ω K) (B : Layout K) (S : Set B.Candidate)
  (row : ∀ j, D j → Ω)

/-- Selecting a set of questions in the rank table and selecting those
primitive evaluations before generating the equations give the same data. -/
theorem selected_questions (s : Set J) :
    (M.equations B S).bundle row s =
      (M.pick (Equations.coordinate row s)).equations B S := rfl

/-- No further test is needed on the input to the query procedure. -/
theorem query_input (v : N → R) :
    v ∈ (M.equations B S).inputs ↔ M.Valid B v := M.input_iff B S v

/-- Each answer coordinate reads the indicated original primitive operation. -/
theorem actual_reply (v : (M.equations B S).inputs) (j : J) (d : D j) :
    (M.equations B S).ask row j v d = M.network.read v.val (M.probe (row j d)) :=
  M.observations_apply v.val _

/-- Equality of observed tuples is exactly equality of the primitive
replies, for all selected names and each component of an answer. -/
theorem actual_agreement (s : Set J) (v w : (M.equations B S).inputs) :
    observe ((M.equations B S).ask row) s v = observe ((M.equations B S).ask row) s w ↔
      ∀ j ∈ s, ∀ d, M.network.read v.val (M.probe (row j d)) =
        M.network.read w.val (M.probe (row j d)) := by
  rw [observe_eq_iff]
  exact forall_congr' fun j => forall_congr' fun _ => by
    rw [funext_iff]
    exact forall_congr' fun d => by rw [M.actual_reply, M.actual_reply]

variable [DecidablePred (· ∈ enabled B S)] [Fintype ↥(enabled B S)]

/-- A concrete answer to the adaptive problem is valid exactly when the
corresponding operation corrections obey all original face laws. -/
theorem correction_laws (aligned : M.Aligned) (v : (M.equations B S).inputs)
    (h : Columns A B S → R) :
    (M.equations B S).numerical v (some h) ↔
      ∀ f a, M.network.compare v.val f (evaluate M.network.M
        (M.network.translations v.val + spread B S R A h) (K.left f) a) =
        evaluate M.network.M (M.network.translations v.val + spread B S R A h) (K.right f) a :=
  M.repaired_iff B S aligned v.val h

variable {k : Type*} [Field k] (F : Data k I N A Ω K)
  (L : Edge V → (A → k) ≃ᵃ[k] (A → k)) (h : F.Aligned)
  (x : (F.equations B S).inputs)

/-- The true answer asks for an actual scoped repair of the reference. -/
theorem decision_repair (z : Bool) :
    (F.equations B S).decision x z ↔
      (z = true ↔ Nonempty (Repair (F.network.actual L h x.val) B S)) := by
  rw [F.repair_iff B S L x.val h]
  rfl

/-- Returning failure is allowed precisely when the actual scoped repair
type is empty. -/
theorem failure_repair :
    (F.equations B S).numerical x none ↔
      IsEmpty (Repair (F.network.actual L h x.val) B S) := by
  rw [← not_nonempty_iff, F.repair_iff B S L x.val h]
  rfl

end SHIGURE.Ariadne.Regular.Data
