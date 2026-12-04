import Formal.SHIGURE.Part3.ConstrainedChanges.PathExamples

/-! # The unchanged Busy Law with a variable finish in Example 8.15 -/

universe u

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- The original Busy carrier, begin and apply remain fixed when the finish formula changes. -/
noncomputable def oldFixedLawSystem (p : Parameters R) : PartialSystem (Phase R) where
  State := (system R (oldParameters R p.delta p.mu)).State
  step e := match e with
    | .begin => (system R (oldParameters R p.delta p.mu)).step .begin
    | .applyIdle a => (system R (oldParameters R p.delta p.mu)).step (.applyIdle a)
    | .applyBusy a => (system R (oldParameters R p.delta p.mu)).step (.applyBusy a)
    | .finish => fun x => Part.some (finish R p x.val)

/-- The old Law annihilates the observed finish difference for every interpolation coefficient. -/
theorem oldFixedLaw_finish_observation (p : Parameters R) (x : Busy R (oldParameters R p.delta p.mu)) :
    readIdle R (finish R p x.val) = readBusy R x.val := by
  have h : p.mu * (x.val.2.2 - x.val.2.1) = 0 := by
    simpa only [law, oldParameters, sub_zero, mul_one] using x.property
  apply sub_eq_zero.mp
  rw [read_finish, show law R p x.val = (1 - p.rho) * (p.mu * (x.val.2.2 - x.val.2.1)) by
    unfold law
    ring, h, mul_zero]

/-- All primitive operations have their full source domain in the fixed-law system. -/
def OldFixedLawTotal (p : Parameters R) : Prop :=
  ∀ {s t : Phase R} (e : Operation R s t) (x : (oldFixedLawSystem R p).State s),
    ((oldFixedLawSystem R p).step e x).Dom

/-- The actual Busy application forces the old coefficient equation independently of rho. -/
theorem oldFixedLaw_total_iff (p : Parameters R) : OldFixedLawTotal R p ↔ p.mu * p.delta = 0 := by
  let q := oldParameters R p.delta p.mu
  constructor
  · intro h
    have hclosed : Closed R q := fun a x hx => (h (.applyBusy a) ⟨x, hx⟩).1
    simpa only [q, oldParameters, sub_zero, mul_one] using (closed_iff R q).mp hclosed
  · intro h s t e x
    have total : ∀ {s t : Phase R} (e : Operation R s t) (x : (system R q).State s),
        ((system R q).step e x).Dom :=
      (system_total_iff R q).mpr (old_all_words R p.delta p.mu h).1
    cases e with
    | begin => exact total Operation.begin x
    | applyIdle a => exact total (Operation.applyIdle a) x
    | applyBusy a => exact total (Operation.applyBusy a) x
    | finish => exact True.intro

/-- A fixed-law candidate retains all three named parameters and passes the actual domain test. -/
abbrev OldFixedCandidate := {p : Parameters R // OldFixedLawTotal R p}

end SHIGURE.ConstrainedChanges.PhaseLedger
