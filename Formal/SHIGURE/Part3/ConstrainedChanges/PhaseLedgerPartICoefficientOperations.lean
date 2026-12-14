import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartICoefficientFamily

/-! # The actual Part I finish operation under coefficient change -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory

variable (R : Type u) [CommRing R] {S : Type u} [CommRing S]

/-- Use the transported Part I record along a ring map to identify the candidate controlling the
Busy carrier and finish in Example 8.15. -/
private theorem finishPartIUnitBaseChange_candidate (f : R →+* S) (x : FinishPartIUnitFiber R) :
    ((finishPartIUnitBaseChange R f).obj x).fst.fst.toCandidate S =
      Candidate.map R f (x.fst.fst.toCandidate R) := by
  rw [finishPartIUnitBaseChange_record]
  exact Subtype.ext rfl

/-- The Busy carrier of an actual Part I solution maps to the Busy carrier of its coefficient image. -/
def finishPartIBusyBaseChange (f : R →+* S) (x : FinishPartIUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    Busy S (((finishPartIUnitBaseChange R f).obj x).fst.fst.toCandidate S).val := by
  refine ⟨(f z.val.1, f z.val.2.1, f z.val.2.2), ?_⟩
  rw [finishPartIUnitBaseChange_candidate]
  exact (coefficient_change_formulas R f (x.fst.fst.toCandidate R).val 0 z.val (0, 0)).1.trans
    ((congrArg f z.property).trans (map_zero f))

/-- Choose the finish edge from Busy to Idle in Example 8.15 to read its operation in the extended
Part I protocol. -/
private def oneFinishPath : Quiver.Path (.busy : Phase R) .idle :=
  .cons .nil Operation.finish

/-- The original one-step finish path from Busy to Idle, included in the Part I
execution category. Use `partI_finish_value` to evaluate its protocol step. -/
def partIFinishArrow :
    (.inl ((Paths.of (Phase R)).obj .busy) : LedgerExecution R) ⟶
      .inl ((Paths.of (Phase R)).obj .idle) :=
  (Sum.inl_ (Paths (Phase R)) (Discrete (PUnit.{u+1}))).map
    (show (Paths.of (Phase R)).obj .busy ⟶ (Paths.of (Phase R)).obj .idle from oneFinishPath R)

/-- The protocol step of `partIFinishArrow` evaluates to the written finish operation on Busy states. -/
theorem partI_finish_value (p : Candidate R) (z : Busy R p.val) :
    Protocol.symbolValue (namedPhasePartIModel R p).model.obj (.step (partIFinishArrow R)) z =
      finish R p.val z.val :=
  partI_phase_path_apply R p (oneFinishPath R) z ⟨True.intro, True.intro⟩

/-- The protocol step of `partIFinishArrow` commutes with coefficient change on every Busy input. -/
theorem finishPartIBusyBaseChange_finish (f : R →+* S) (x : FinishPartIUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    Protocol.symbolValue
        (namedPhasePartIModel S (((finishPartIUnitBaseChange R f).obj x).fst.fst.toCandidate S)).model.obj
        (.step (partIFinishArrow S)) (finishPartIBusyBaseChange R f x z) =
      (f (Protocol.symbolValue (namedPhasePartIModel R (x.fst.fst.toCandidate R)).model.obj
          (.step (partIFinishArrow R)) z).1,
        f (Protocol.symbolValue (namedPhasePartIModel R (x.fst.fst.toCandidate R)).model.obj
          (.step (partIFinishArrow R)) z).2) := by
  simp only [partI_finish_value]
  have h := (coefficient_change_formulas R f (x.fst.fst.toCandidate R).val 0 z.val (0, 0)).2.2.1
  change finish S (((finishPartIUnitBaseChange R f).obj x).fst.fst.toCandidate S).val
      (f z.val.1, f z.val.2.1, f z.val.2.2) = _
  rw [finishPartIUnitBaseChange_candidate]
  exact h

end SHIGURE.ConstrainedChanges.PhaseLedger
