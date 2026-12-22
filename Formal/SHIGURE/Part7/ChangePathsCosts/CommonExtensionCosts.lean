import Formal.SHIGURE.Part7.ChangePathsCosts.CommonExtensionPaths

/-! # Appendix E.5: one common extension permits different step costs

## Implementation notes

Fix the nonidentity collapse map and both external identifications in Appendix E.5
while varying only the invariant fee. Restrict the distance test to one step because a
stationary path at the same internal vertex would otherwise realize zero for every
fee.
-/

namespace SHIGURE.CommonExtension

open CategoryTheory SemanticChanges ConstrainedChanges AdmissiblePathsCosts
open scoped ENNReal

noncomputable section

/-- A genuine model arrow in the extension collapses the second carrier element. -/
def squash : lifted false ⟶ lifted false :=
  ⟨{ onSort := fun _ _ => false
     total_comm := by intro t _; cases t <;> rfl
     relation_mem := fun r => nomatch r
     partial_mem := fun p => nomatch p
     partial_comm := fun p => nomatch p
     quantity_comm := fun q => nomatch q }⟩

/-- There is a change even though its two objects agree. -/
theorem squash_ne_id : squash ≠ 𝟙 (lifted false) := by
  intro h
  exact Bool.false_ne_true
    (congrArg (fun a : lifted false ⟶ lifted false => a.hom.onSort () true) h)

/-- The same primitive one-step rule is used with every fee. -/
def rules : Discrete Unit ⥤ ChangeGroupoid (Model extension.theory) :=
  (Functor.const _).obj (SemanticChanges.change _ squash)

/-- The endpoint and incidence arrows are literally identities in the common theory. -/
def direct : Between rules (lifted false) (lifted false) 1 :=
  generalFixedPathObj rules 1 _ _
    ⟨fun _ => ⟨lifted false⟩, fun _ => ⟨()⟩, fun _ => Iso.refl _, fun _ => Iso.refl _⟩
    (by intro j; cases j <;> exact Iso.refl _)

/-- The two external models and their identifications are also fixed independently of the fee. -/
def directOver :
    PathOver leg leg rules 1 (position 1) (fixed (lifted false) (lifted false))
      (joined false) (joined true) :=
  pathOver direct (eqToIso (pullback_lifted false)) liftedFlip

/-- A comparison-invariant fee on that very rule. -/
def charge (r : ℝ≥0∞) : StepCost (Discrete Unit) :=
  ofInvariant (fun _ => r) (by intros; rfl)

/-- Every path with these data of length one costs the chosen amount. -/
theorem charge_eq (r : ℝ≥0∞) (x : GeneralChangePath rules 1) :
    pathCost (charge r) x = r :=
  pathCost_one (charge r) x

/-- Both cost functions and the one step have precisely the same input rules and reducts,
but assign unequal fees and unequal total costs to the same fixed path. -/
theorem fees_differ :
    charge 0 ≠ charge 1 ∧
      pathCost (charge 0) directOver.fst.fst ≠ pathCost (charge 1) directOver.fst.fst := by
  have h : pathCost (charge 0) directOver.fst.fst ≠
      pathCost (charge 1) directOver.fst.fst := by
    rw [charge_eq, charge_eq]
    exact zero_ne_one
  exact ⟨fun e => h (congrArg (fun c => pathCost c directOver.fst.fst) e), h⟩

/-- With the two reducts fixed in the actual endpoint fiber of Appendix E.5,
the costs realized by all one-step paths still form the chosen singleton. -/
theorem external_costs (r : ℝ≥0∞) :
    {t | ∃ x : PathOver leg leg rules 1 (position 1) (fixed (lifted false) (lifted false))
        (joined false) (joined true), pathCost (charge r) x.fst.fst = t} = {r} := by
  ext t
  constructor
  · rintro ⟨x, hx⟩
    exact hx.symm.trans (charge_eq r _)
  · intro h
    exact ⟨directOver, (charge_eq r _).trans (Eq.symm h)⟩

/-- A common condition that excludes shortcutting the prescribed change by an empty path. -/
def oneStepOnly : Conditions rules (lifted false) (lifted false) :=
  fun n _ => n = 1

/-- The extra path condition accepts the charged step and excludes the empty path
with the same two external identifications. -/
theorem oneStepOnly_test :
    directOver.fst ∈ oneStepOnly 1 ∧ (joinedStationary rules).fst ∉ oneStepOnly 0 :=
  ⟨rfl, Nat.zero_ne_one⟩

/-- Even the full attainable set for this fixed one-step problem varies with the fee. -/
theorem costs_oneStep (r : ℝ≥0∞) :
    costs (charge r) rules (lifted false) (lifted false) oneStepOnly = {r} := by
  ext t
  constructor
  · rintro ⟨n, x, h, ht⟩
    change n = 1 at h
    subst n
    exact ht.symm.trans (charge_eq r x.fst)
  · intro h
    exact ⟨1, directOver.fst, rfl, (charge_eq r _).trans (Eq.symm h)⟩

/-- Thus every chosen fee occurs as the infimum with identical rules and endpoint data. -/
theorem distance_oneStep (r : ℝ≥0∞) :
    distance (charge r) rules (lifted false) (lifted false) oneStepOnly = r := by
  rw [distance_eq_sInf, costs_oneStep, sInf_singleton]

end

end SHIGURE.CommonExtension
