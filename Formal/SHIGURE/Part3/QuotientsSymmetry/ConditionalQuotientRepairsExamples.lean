import Formal.SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairs

/-! # A nontrivial operation quotient with retained reidentification

Chapter 9.2's conditional comparison on a four-state operation system. The
operation flips the observed coordinate, the quotient removes the other
coordinate, and the fixed identification flips that unobserved coordinate.
The same requirement rejects the identity map. A semantic section provides
the negative instance for independent surjective admissibility.
-/

noncomputable section

namespace SHIGURE.QuotientsSymmetry.ConditionalExamples

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

/-- Four states with a genuine nonidentity primitive operation and a two-valued readout. -/
def pairSystem : UnarySystem Unit Bool where
  State := Bool × Bool
  operation _ x := (!x.1, x.2)
  observe := Prod.fst

/-- The two observed states still have the nonidentity operation. -/
def visibleSystem : UnarySystem Unit Bool where
  State := Bool
  operation _ x := !x
  observe := id

/-- The quotient removes only the unobserved coordinate. -/
def projection : pairSystem ⟶ visibleSystem where
  toFun := Prod.fst
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- This actual semantic map is surjective independently of any requirement. -/
theorem projection_surjective : Function.Surjective projection.toFun :=
  fun b => ⟨(b, false), rfl⟩

/-- A semantic section reaches only half of the four-state system. -/
def inclusion : visibleSystem ⟶ pairSystem where
  toFun b := (b, false)
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- The admissibility predicate has a negative instance among actual semantic arrows. -/
theorem inclusion_not_surjective : ¬ Function.Surjective inclusion.toFun := by
  intro h
  obtain ⟨b, hb⟩ := h (false, true)
  exact Bool.false_ne_true (congrArg Prod.snd hb)

/-- Positive instance of the full-subgroupoid predicate. -/
theorem projection_admissible :
    SurjectiveChangeProperty (change (UnarySystem Unit Bool) projection) :=
  projection_surjective

/-- Negative instance of the same predicate with a semantic section. -/
theorem inclusion_not_admissible :
    ¬ SurjectiveChangeProperty (change (UnarySystem Unit Bool) inclusion) :=
  inclusion_not_surjective

/-- A source reidentification which changes actual states while preserving all primitive data. -/
def twist : pairSystem ⟶ pairSystem where
  toFun x := (x.1, !x.2)
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- The nonidentity source reidentification is its own inverse. -/
def twistIso : pairSystem ≅ pairSystem where
  hom := twist
  inv := twist
  hom_inv_id := by
    apply UnarySystem.Hom.ext
    funext x
    exact Prod.ext rfl (Bool.not_not x.2)
  inv_hom_id := by
    apply UnarySystem.Hom.ext
    funext x
    exact Prod.ext rfl (Bool.not_not x.2)

/-- The relation asks to identify states differing only in their second coordinate. -/
def requirement (x y : pairSystem.State) : Prop := x.1 = y.1

/-- The actual noninjective quotient with a nonidentity fixed source identification. -/
def reidentifiedProjection : SurjectiveSourceFiber pairSystem :=
  endpointFiberObj surjectiveSource (⟨pairSystem⟩ : ModelGroupoid _)
    ⟨⟨Arrow.mk projection⟩, projection_surjective⟩ (Core.isoMk twistIso)

/-- The original identification was not silently replaced by the identity. -/
theorem reidentifiedProjection_identification_ne_refl :
    reidentifiedProjection.identification ≠ Iso.refl pairSystem := by
  intro h
  have e := congrArg (fun i => i.hom.toFun (false, false)) h
  exact Bool.false_ne_true (congrArg Prod.snd e).symm

/-- The accepted evaluation checks the fixed-source relation after the retained twist. -/
theorem reidentifiedProjection_identifies :
    SurjectiveSourceFiber.Identifies requirement reidentifiedProjection := by
  intro x y h
  exact h

/-- The identity is independently admissible but fails the same required identification. -/
def identityFiber : SurjectiveSourceFiber pairSystem :=
  endpointFiberObj surjectiveSource (⟨pairSystem⟩ : ModelGroupoid _)
    ⟨⟨Arrow.mk (𝟙 pairSystem)⟩, Function.surjective_id⟩ (Iso.refl _)

/-- Negative instance of the fixed-source requirement predicate. -/
theorem identity_not_identifies :
    ¬ SurjectiveSourceFiber.Identifies requirement identityFiber := by
  intro h
  have e := h (false, false) (false, true) rfl
  exact Bool.false_ne_true (congrArg Prod.snd e)

/-- The two-valued evaluation accepts the noninjective, reidentified quotient. -/
theorem projection_evaluation_true :
    ((surjectiveRequirementEvaluation pairSystem requirement).obj reidentifiedProjection).as = true :=
  (surjectiveRequirementEvaluation_true_iff _ _ _).2 reidentifiedProjection_identifies

/-- It rejects the identity, despite the latter's surjectivity. -/
theorem identity_evaluation_ne_true :
    ((surjectiveRequirementEvaluation pairSystem requirement).obj identityFiber).as ≠ true := by
  exact fun h => identity_not_identifies
    ((surjectiveRequirementEvaluation_true_iff _ _ _).1 h)

/-- The accepted object keeps the nonidentity source identification as data. -/
def acceptedProjection : ConditionalSurjectiveChanges pairSystem requirement :=
  conditionalSurjectiveObj _ _ reidentifiedProjection reidentifiedProjection_identifies

/-- Strictification computes the expected quotient, rather than choosing an unrelated representative. -/
theorem acceptedProjection_strict_q :
    (conditionalRepair pairSystem requirement acceptedProjection).q = projection := by
  apply UnarySystem.Hom.ext
  rfl

/-- The existing classification applies to this actual operation-system example. -/
def exampleIntervalEquivalence :
    ConditionalSurjectiveChanges pairSystem requirement ≌
      Discrete (RepairInterval pairSystem requirement) :=
  conditionalSurjectiveIntervalEquivalence _ _

/-- An empty state system still has named operations and observations. -/
def emptySystem : UnarySystem Unit Unit where
  State := PEmpty
  operation _ x := nomatch x
  observe x := nomatch x

/-- All requirements on the empty source give an actual object of the same conditional fiber. -/
theorem emptyConditional_nonempty (R : emptySystem.State → emptySystem.State → Prop) :
    Nonempty (ConditionalSurjectiveChanges emptySystem R) := by
  let Q : QuotientRepair emptySystem R :=
    { target := emptySystem
      q := 𝟙 emptySystem
      surjective := Function.surjective_id
      identifies := fun x => nomatch x }
  exact ⟨repairConditionalObj emptySystem R Q⟩

end SHIGURE.QuotientsSymmetry.ConditionalExamples
