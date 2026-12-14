import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerCoefficientFamily

/-! # The repaired operation and state carrier of the single-ledger solution -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory

variable (R : Type u) [CommRing R]

/-- Use the single finish edge in the phase-only execution category to evaluate the repaired
operation of Example 8.15. -/
private def singleLedgerFinishWord : Quiver.Path (.busy : Phase R) .idle :=
  .cons .nil Operation.finish

/-- The arrow of the phase execution category interpreting one finish operation. -/
def singleLedgerFinishArrow :
    (Paths.of (Phase R)).obj .busy ⟶ (Paths.of (Phase R)).obj .idle :=
  singleLedgerFinishWord R

/-- The actual phase-only finish symbol uses the same primitive on each Busy state. -/
theorem singleLedgerSource_finish_value (p : Candidate R) (z : Busy R p.val) :
    Protocol.symbolValue (singleLedgerSourceModel R p).model.obj (.step (singleLedgerFinishArrow R)) z =
      finish R p.val z.val :=
  singleLedgerSource_path_apply R p (singleLedgerFinishWord R) z ⟨True.intro, True.intro⟩

/-- The chosen value identification gives both units and hence the repaired finish and Busy carrier. -/
theorem finishSingleLedgerUnit_repaired (x : FinishSingleLedgerUnitFiber R) :
    let c := x.fst.fst.toCandidate R
    let p := c.val
    p.rho = 1 ∧
      (∀ z : AmbientBusy R, x.fst.fst.obj.finishOp z = (z.1 + p.mu * z.2.2, z.2.1 - p.mu * z.2.2)) ∧
      (∀ z : Busy R p, Protocol.symbolValue (singleLedgerSourceModel R c).model.obj
        (.step (singleLedgerFinishArrow R)) z = (z.val.1 + p.mu * z.val.2.2, z.val.2.1 - p.mu * z.val.2.2)) ∧
      Nonempty (Busy R p ≃ AmbientBusy R) := by
  let c := x.fst.fst.toCandidate R
  let p := c.val
  have h := Discrete.eq_of_hom x.iso.hom
  change (p.delta, p.mu) = x.snd.as.val at h
  have units : IsUnit (p.delta, p.mu).1 ∧ IsUnit (p.delta, p.mu).2 := by
    rw [h]
    exact x.snd.as.property
  have hr := coefficient_eq_one R p units.1 units.2 c.property.1
  have eqp : p = ⟨p.delta, p.mu, 1⟩ := Parameters.ext rfl rfl hr
  have repaired (z : AmbientBusy R) :
      finish R p z = (z.1 + p.mu * z.2.2, z.2.1 - p.mu * z.2.2) :=
    (congrArg (fun q => finish R q z) eqp).trans (repaired_finish R p.delta p.mu z)
  refine ⟨hr, ?_, ?_, ⟨(Equiv.cast (congrArg (Busy R) eqp)).trans
    (repairedBusyEquiv R p.delta p.mu)⟩⟩
  · intro z
    exact (congrFun (FinishAdmitted.finish_eq R x.fst.fst) z).trans (repaired z)
  · intro z
    exact (singleLedgerSource_finish_value R c z).trans (repaired z.val)

variable {S : Type u} [CommRing S]

/-- Read the mapped candidate from the transported single-ledger record to verify the Busy law and
finish formula along any ring map in Example 8.15. -/
private theorem singleLedgerUnitBaseChange_candidate (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    ((finishSingleLedgerUnitBaseChange R f).obj x).fst.fst.toCandidate S =
      Candidate.map R f (x.fst.fst.toCandidate R) := by
  rw [finishSingleLedgerUnitBaseChange_record]
  exact Subtype.ext rfl

/-- The original Busy carrier maps to the actual transported single-ledger source. -/
def finishSingleLedgerBusyBaseChange (f : R →+* S) (x : FinishSingleLedgerUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    Busy S (((finishSingleLedgerUnitBaseChange R f).obj x).fst.fst.toCandidate S).val := by
  refine ⟨(f z.val.1, f z.val.2.1, f z.val.2.2), ?_⟩
  rw [singleLedgerUnitBaseChange_candidate]
  exact (coefficient_change_formulas R f (x.fst.fst.toCandidate R).val 0 z.val (0, 0)).1.trans
    ((congrArg f z.property).trans (map_zero f))

/-- The actual finish symbols and Busy carriers of the solutions commute with coefficient change. -/
theorem finishSingleLedgerBusyBaseChange_finish (f : R →+* S) (x : FinishSingleLedgerUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    Protocol.symbolValue
        (singleLedgerSourceModel S (((finishSingleLedgerUnitBaseChange R f).obj x).fst.fst.toCandidate S)).model.obj
        (.step (singleLedgerFinishArrow S)) (finishSingleLedgerBusyBaseChange R f x z) =
      (f (Protocol.symbolValue (singleLedgerSourceModel R (x.fst.fst.toCandidate R)).model.obj
          (.step (singleLedgerFinishArrow R)) z).1,
        f (Protocol.symbolValue (singleLedgerSourceModel R (x.fst.fst.toCandidate R)).model.obj
          (.step (singleLedgerFinishArrow R)) z).2) := by
  simp only [singleLedgerSource_finish_value]
  have h := (coefficient_change_formulas R f (x.fst.fst.toCandidate R).val 0 z.val (0, 0)).2.2.1
  change finish S (((finishSingleLedgerUnitBaseChange R f).obj x).fst.fst.toCandidate S).val
      (f z.val.1, f z.val.2.1, f z.val.2.2) = _
  rw [singleLedgerUnitBaseChange_candidate]
  exact h

end SHIGURE.ConstrainedChanges.PhaseLedger
