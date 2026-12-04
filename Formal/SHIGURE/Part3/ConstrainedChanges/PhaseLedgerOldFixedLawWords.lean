import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLaw

/-! # The old-law candidate executes and observes the original phase words -/

universe u

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- Read the same ledger balance from the fixed idle and Busy coordinates. -/
noncomputable def oldFixedLawProjection (p : Parameters R) :
    StateMap (translation R) (oldFixedLawSystem R p) (Ledger.atomic R) where
  mapState := (projection R (oldParameters R p.delta p.mu)).mapState

/-- The original word translation commutes with each named fixed-law operation. -/
theorem oldFixedLaw_forward (p : Parameters R) : ForwardSimulation (oldFixedLawProjection R p) := by
  intro s t e x hx
  have forward : ForwardSimulation (projection R (oldParameters R p.delta p.mu)) :=
    projection_forward R (oldParameters R p.delta p.mu)
  cases e with
  | begin => exact forward Operation.begin x hx
  | applyIdle a => exact forward (Operation.applyIdle a) x hx
  | applyBusy a => exact forward (Operation.applyBusy a) x hx
  | finish => exact ⟨True.intro, oldFixedLaw_finish_observation R p x⟩

/-- Every typed phase word is executable at every source state of a fixed-law candidate. -/
theorem oldFixedLaw_run_dom (p : OldFixedCandidate R) {s t : Phase R} (w : Quiver.Path s t)
    (x : (oldFixedLawSystem R p.val).State s) : ((oldFixedLawSystem R p.val).run w x).Dom := by
  induction w with
  | nil => exact True.intro
  | cons w e ih => exact ⟨ih, p.property e (((oldFixedLawSystem R p.val).run w x).get ih)⟩

/-- The readout after every word equals that of its original atomic translation. -/
theorem oldFixedLaw_word_observation (p : OldFixedCandidate R) {s t : Phase R} (w : Quiver.Path s t)
    (x : (oldFixedLawSystem R p.val).State s) :
    let h := oldFixedLaw_run_dom R p w x
    let r := oldFixedLawProjection R p.val
    r.mapState t (((oldFixedLawSystem R p.val).run w x).get h) =
      ((Ledger.atomic R).run ((translation R).word w) (r.mapState s x)).get
        (run_dom_forward r (oldFixedLaw_forward R p.val) w x h) :=
  run_value (oldFixedLawProjection R p.val) (oldFixedLaw_forward R p.val) w x
    (oldFixedLaw_run_dom R p w x)

end SHIGURE.ConstrainedChanges.PhaseLedger
