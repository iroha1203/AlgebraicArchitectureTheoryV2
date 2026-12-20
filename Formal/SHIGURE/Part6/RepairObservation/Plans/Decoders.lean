import Formal.SHIGURE.Part6.RepairObservation.Effective.Anchor
import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision
import Formal.SHIGURE.Part6.RepairObservation.Effective.Output
import Formal.SHIGURE.Part6.RepairObservation.Plans.Replies
import Formal.SHIGURE.Part6.RepairObservation.Plans.Schedule

/-! # Matrix algorithms producing executable decoders

## Implementation notes

Proposition 21.9 and Theorem 21.25. Both routines first test the joint
system. On a nonempty feasible locus the two kernel tests differ. After
a positive test, the numerical solver is run at a representative determined
by the history alone. Its tag suffices to make a decision. For a concrete
answer we preserve all the coordinates of its solution.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j a
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
  {n p q k : ℕ} {J : Type j} [LinearOrder J] {A : J → Type a}
  (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n)
  (lift : ∀ j, A j → R)

/-- Schedule test and Boolean decoder using the computed anchor. -/
def decisionDecoder : Decoder A Bool :=
  fromScan (P.anchor σ) false (P.decisionFailure σ O)
    fun S h => (P.output σ O S (replies lift h)).isSome

/-- Numerical decoder. Successful decoding can return the failure symbol
for an insoluble input, distinct from refusing the schedule. -/
def numericalDecoder : Decoder A (Option (Fin p → R)) :=
  fromScan (P.anchor σ) none (P.numericalFailure σ O)
    fun S h => P.output σ O S (replies lift h)

variable (Q : ∀ j, P.F → A j)
  (reads : ∀ j v, O.m j ∣ (O.A *ᵥ v.val) j - lift j (Q j v))

omit [IsDomain R] [DecidableEq R] in
include reads in
/-- Every actual history supplies a consistent right hand side. -/
theorem matches_record (js : List J) (v : P.F) :
    O.Matches js.toFinset (replies lift (record Q v js)) v.val := by
  intro j hj
  rw [replies_record lift Q v js hj]
  exact reads j v

include reads in
/-- The decision scan suffices to certify the entire executable decoder. -/
theorem decodes_decision (test : (∃ v ∈ P.F, P.E.Solvable v) → ∀ s,
    P.decisionFailure σ O s = none ↔
      Selects (observe Q (s : Set J)) (fun v => P.E.Decision v.val)) :
    Decodes Q (fun v => P.E.Decision v.val) (P.decisionDecoder σ O lift) := by
  apply decodes_fromScan
  · exact fun h v => (P.uniform_failure σ h v.val v.property).1
  · exact fun a h => test ((P.anchor_exists_iff σ).mp ⟨a, h⟩)
  · intro js hs v
    exact P.output_decision σ O _ _ ((P.decisionFailure_none_iff σ O _).mp hs)
      v.property (P.matches_record O lift Q reads js v)

include reads in
/-- The numerical scan suffices to certify the decoder with the full output. -/
theorem decodes_numerical (test : (∃ v ∈ P.F, P.E.Solvable v) → ∀ s,
    P.numericalFailure σ O s = none ↔
      Selects (observe Q (s : Set J)) (fun v => P.E.Valid v.val)) :
    Decodes Q (fun v => P.E.Valid v.val) (P.numericalDecoder σ O lift) := by
  apply decodes_fromScan
  · exact fun h v => (P.uniform_failure σ h v.val v.property).2
  · exact fun a h => test ((P.anchor_exists_iff σ).mp ⟨a, h⟩)
  · intro js hs v
    exact P.output_numerical σ O _ _ ((P.numericalFailure_none_iff σ O _).mp hs)
      v.property (P.matches_record O lift Q reads js v)

end SHIGURE.Correction.Effective.Data
