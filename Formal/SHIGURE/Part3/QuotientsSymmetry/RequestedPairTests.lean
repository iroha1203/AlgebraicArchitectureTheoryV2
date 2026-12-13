import Formal.SHIGURE.Part3.QuotientsSymmetry.CongruenceExamples
import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialQuotientExamples
import Formal.SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairsExamples

/-! # Test the requested relation before closing under operations

API examples for the requests of Examples 9.3 and 9.22 and the
conditional quotient of §9.2. The order of a pair matters here.

## Implementation notes

The tests use actual states both before and after the first quotient.
A generated congruence would add pairs that need not be requested.
-/

namespace SHIGURE.QuotientsSymmetry

namespace ThreeStateExample

/-- API example for Example 9.3. The requirement selects precisely the oriented pair on the three original states. -/
theorem original_pair : requirement 0 1 ∧ ¬ requirement 1 0 :=
  ⟨⟨rfl, rfl⟩, fun h => absurd h.1 (by decide)⟩

/-- API example for the two-stage quotient of §9.2. Start with Example 9.3.
After quotient by equality, the reverse pair still has no requested lift. -/
theorem quotient_pair :
    let θ : OperationCongruence system := ⊥
    let q := Quotient.mk θ.toSetoid
    quotientRequirement system θ requirement (q 0) (q 1) ∧
      ¬ quotientRequirement system θ requirement (q 1) (q 0) := by
  intro θ q
  refine ⟨⟨0, 1, original_pair.1, rfl, rfl⟩, ?_⟩
  rintro ⟨a, b, h, h₁, _⟩
  have e : (1 : Fin 3) = a :=
    (OperationCongruence.bot_iff (A := system) 1 a).mp (Quotient.exact h₁)
  exact absurd (e.trans h.1) (by decide)

end ThreeStateExample

namespace ConflictingDomainExample

/-- API example for Construction 9.19. The requested states of Example 9.22
are both present, so replacing the second by the adjoined bottom fails. -/
theorem requested_pair :
    requirement true false ∧ ¬ requirement false true ∧
    system.liftRequirement requirement (some true) (some false) ∧
    ¬ system.liftRequirement requirement (some true) none := by
  refine ⟨⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1,
    (system.liftRequirement_some_iff requirement true false).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, h, _⟩
  cases h

end ConflictingDomainExample

/-- API example for the conditional comparison in §9.2. Only the observed
coordinate of the second state changes. -/
theorem ConditionalExamples.requested_pair :
    ConditionalExamples.requirement (true, false) (true, true) ∧
    ¬ ConditionalExamples.requirement (true, false) (false, true) :=
  ⟨rfl, fun h => Bool.false_ne_true h.symm⟩

end SHIGURE.QuotientsSymmetry
