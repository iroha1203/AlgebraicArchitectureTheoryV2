import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialQuotients
import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialSplittings

/-! # Conflicting partial domains

Example 9.22 contrasts a failed universal identification with an identity repair.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

namespace ConflictingDomainExample

/-- Example 9.22: `true` is `x`, `false` is `y`, and the unique operation fixes only `x`. -/
def system : PartialUnarySystem Unit Unit where
  State := Bool
  operation _ x := if x then Part.some true else Part.none
  observe _ := ()

/-- Example 9.22's requested identification of the two differently defined states. -/
def requirement (x y : system.State) : Prop := x = true ∧ y = false

/-- Example 9.22's totalized operation fixes the defined state. -/
theorem total_operation_x : system.totalOperation () (some true) = some true := by
  classical
  simp [PartialUnarySystem.totalOperation, system, Part.toOption]

/-- Example 9.22's totalized operation sends the undefined state to bottom. -/
theorem total_operation_y : system.totalOperation () (some false) = none := by
  classical
  simp [PartialUnarySystem.totalOperation, system, Part.toOption]

/-- Closing the input requirement under the actual total operation identifies `x` and bottom. -/
theorem generated_relates_x_bottom :
    generated system.totalize (system.liftRequirement requirement) (some true) none := by
  have hxy : generated system.totalize (system.liftRequirement requirement)
      (some true) (some false) :=
    requirement_le_generated _ _ _ _ ⟨true, false, rfl, rfl, rfl, rfl⟩
  have hop := (generated system.totalize (system.liftRequirement requirement)).stable () hxy
  change generated system.totalize (system.liftRequirement requirement)
    (system.totalOperation () (some true)) (system.totalOperation () (some false)) at hop
  rw [total_operation_x, total_operation_y] at hop
  exact hop

/-- The separated observation distinguishes the newly identified states. -/
theorem observation_x_ne_bottom :
    system.totalize.observe (some true) ≠ system.totalize.observe none := by
  exact system.totalObserve_some_ne_none true

/-- Example 9.22: the required generated congruence exceeds future-observation equivalence. -/
theorem generated_not_le_observation :
    ¬ generated system.totalize (system.liftRequirement requirement) ≤
      observationCongruence system.totalize := by
  intro h
  exact observation_x_ne_bottom (h generated_relates_x_bottom [])

/-- Example 9.22: Theorem 9.20's entire interval is empty. -/
theorem interval_isEmpty : IsEmpty (system.PartialRepairInterval requirement) := by
  refine ⟨fun θ => generated_not_le_observation (θ.property.1.trans θ.property.2)⟩

/-- Example 9.22: no exact-domain quotient can realize the requested pair. -/
theorem no_partial_quotient_repair :
    ¬ Nonempty (PartialQuotientRepair system requirement) := by
  intro h
  exact generated_not_le_observation
    ((system.partialQuotientRepair_nonempty_iff requirement).mp h)

/-- The same system admits the identity quotient when no identifications are requested. -/
def identityRepair : PartialQuotientRepair system (fun _ _ => False) where
  target := system
  q := 𝟙 system
  surjective x := ⟨x, rfl⟩
  identifies _ _ h := False.elim h

/-- Theorem 9.21's fixed requirement subcategory contains the identity split for an empty request. -/
theorem identity_splitting_empty :
    partialRequiredSplittingProperty system (fun _ _ => False) (Splitting.identity system) := by
  exact ⟨rfl, fun _ _ h => False.elim h⟩

/-- The requested pair in Example 9.22 is rejected by the fixed requirement predicate itself. -/
theorem identity_splitting_not_requirement :
    ¬ partialRequiredSplittingProperty system requirement (Splitting.identity system) := by
  rintro ⟨h, hR⟩
  have hc := hR true false ⟨rfl, rfl⟩
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  change true = false at hc
  cases hc

/-- Theorem 9.21's idempotent subcategory contains the identity for an empty request. -/
theorem identity_idempotent_empty :
    partialRequiredIdempotentProperty system (fun _ _ => False)
      (CommutingIdempotent.identity system) := by
  exact ⟨rfl, fun _ _ h => False.elim h⟩

/-- The same concrete pair is rejected independently on the idempotent side. -/
theorem identity_idempotent_not_requirement :
    ¬ partialRequiredIdempotentProperty system requirement
      (CommutingIdempotent.identity system) := by
  rintro ⟨h, hR⟩
  have hc := hR true false ⟨rfl, rfl⟩
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  change true = false at hc
  cases hc


/-- Construction 9.19 can also start from total data: this independent model has
exactly Example 9.22's absorbing bottom and separated constant observation. -/
def separatedSystem : PartialUnarySystem.SeparatedTotalization Unit Unit where
  State := Bool
  operation _ x := match x with
    | some true => some true
    | _ => none
  observe := Option.map (fun _ => ())
  operation_none _ := rfl
  observe_none := rfl
  observe_some _ := rfl

/-- Restriction of the independently specified total model recovers the unequal domains. -/
theorem separated_restriction_domains :
    (separatedSystem.toPartial.operation () true).Dom ∧
      ¬ (separatedSystem.toPartial.operation () false).Dom := by
  constructor
  · exact (separatedSystem.toPartial_dom_iff () true).mpr rfl
  · intro h
    have hfalse := (separatedSystem.toPartial_dom_iff () false).mp h
    cases hfalse

/-- Extending the recovered partial model evaluates the independently specified
operation at both ordinary states, including the undefined state's bottom value. -/
theorem separated_restriction_values :
    separatedSystem.toPartial.totalOperation () (some true) = some true ∧
      separatedSystem.toPartial.totalOperation () (some false) = none := by
  constructor
  · exact separatedSystem.toPartial_totalOperation () (some true)
  · exact separatedSystem.toPartial_totalOperation () (some false)

/-- Construction 9.19's independent total models also allow an empty ordinary carrier. -/
def emptySeparatedSystem : PartialUnarySystem.SeparatedTotalization Unit Unit where
  State := PEmpty
  operation _ _ := none
  observe x := match x with
    | none => none
    | some x => nomatch x
  operation_none _ := rfl
  observe_none := rfl
  observe_some x := nomatch x

/-- Restriction does not invent an ordinary state in the empty-carrier total model. -/
theorem empty_separated_restriction_isEmpty : IsEmpty emptySeparatedSystem.toPartial.State := by
  exact ⟨fun x => nomatch x⟩

/-- In the empty-carrier example the extended recovered operation fixes the only
pointed state, as calculated through Construction 9.19's inverse API. -/
theorem empty_separated_restriction_operation (x : Option emptySeparatedSystem.State) :
    emptySeparatedSystem.toPartial.totalOperation () x = x := by
  rw [emptySeparatedSystem.toPartial_totalOperation]
  cases x with
  | none => rfl
  | some x => nomatch x

end ConflictingDomainExample

end SHIGURE.QuotientsSymmetry
