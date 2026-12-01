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

/-- The one-point observed quotient model. -/
abbrev quotientSystem : UnarySystem Unit Unit where
  State := Unit
  operation _ := id
  observe := id

/-- The concrete quotient map of Example 9.9. -/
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

end SwapExample

end SHIGURE.QuotientsSymmetry
