import Formal.SHIGURE.Part3.QuotientsSymmetry.SplittingIdempotents
import Formal.SHIGURE.Part3.QuotientsSymmetry.CongruenceExamples

/-! # Concrete quotient and splitting examples

Example 9.9 tests quotient existence together with failure of a preserving
section. Example 9.3 is imported from the earlier quotient foundation.
They are separated from the shared definitions to keep downstream imports thin.
-/

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

namespace SwapExample

/-- Example 9.9: a two-state transposition and a constant observation. -/
abbrev system : UnarySystem Unit Unit where
  State := Bool
  operation _ := Bool.not
  observe _ := ()

/-- Example 9.9 gives the singleton the identity operation, forcing any preserving section to select
a fixed point. -/
abbrev quotientSystem : UnarySystem Unit Unit where
  State := Unit
  operation _ := id
  observe := id

/-- The constant observation in Example 9.9 lets the map collapsing both swapped states serve as a
quotient repair. -/
def quotientMap : system ⟶ quotientSystem where
  toFun _ := ()
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- The constant observation allows the one-point quotient repair. -/
theorem quotient_repair_exists :
    ∃ Q : QuotientRepair system (fun _ _ => True), Q.target = quotientSystem := by
  refine ⟨{
    target := quotientSystem
    q := quotientMap
    surjective := ?_
    identifies := ?_ }, rfl⟩
  · intro x
    exact ⟨false, Subsingleton.elim _ _⟩
  · intro x y h
    rfl

/-- There is no operation-preserving representative choice for this quotient. -/
theorem no_preserving_section : IsEmpty (PreservingSection quotientMap) := by
  refine ⟨fun hs => ?_⟩
  have h := hs.val.operation_comm () ()
  change hs.val.toFun () = !(hs.val.toFun ()) at h
  cases hb : hs.val.toFun () <;> simp [hb] at h

/-- Equivalently no preserving idempotent can have the universal relation as kernel. -/
theorem no_constant_idempotent :
    ¬ ∃ N : system ⟶ system, N ≫ N = N ∧ ∀ x y, N.toFun x = N.toFun y := by
  rintro ⟨N, hN, hc⟩
  have h := N.operation_comm () false
  have he := hc true false
  change N.toFun true = !(N.toFun false) at h
  rw [he] at h
  cases hb : N.toFun false <;> simp [hb] at h

/-- Theorem 9.8's fixed requirement predicate accepts the identity split for equality. -/
theorem identity_splitting_equality :
    requiredSplittingProperty system (fun x y => x = y) (Splitting.identity system) := by
  refine ⟨rfl, ?_⟩
  intro x y h
  exact h

/-- The universal identification request fails for the same two-state identity split. -/
theorem identity_splitting_not_universal :
    ¬ requiredSplittingProperty system (fun _ _ => True) (Splitting.identity system) := by
  rintro ⟨h, hR⟩
  have hc := hR false true trivial
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  change false = true at hc
  cases hc

/-- Theorem 9.8's independent idempotent requirement predicate accepts equality. -/
theorem identity_idempotent_equality :
    requiredIdempotentProperty system (fun x y => x = y) (CommutingIdempotent.identity system) := by
  refine ⟨rfl, ?_⟩
  intro x y h
  exact h

/-- The universal request fails for the identity idempotent on the same state system. -/
theorem identity_idempotent_not_universal :
    ¬ requiredIdempotentProperty system (fun _ _ => True) (CommutingIdempotent.identity system) := by
  rintro ⟨h, hR⟩
  have hc := hR false true trivial
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  change false = true at hc
  cases hc

end SwapExample

end SHIGURE.QuotientsSymmetry
