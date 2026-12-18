import Formal.SHIGURE.Part6.PartialPresentations.QuantifierGap
import Formal.SHIGURE.Part6.PartialPresentations.ReadOnce

/-! # The two classical outcomes beneath an unknown reading

Use one fixed input in Example 18.7(2). The zero and one completions
give opposite conclusions on tuples, atoms and the corresponding single
leaf. This leaf meets the atomic completeness premise of Theorem 18.8.
-/

namespace SHIGURE.Observation.QuantifierGap

/-- One occurrence of ξ as the sole argument of a test. -/
def tuple : Arguments sig [()] [()] :=
  Term.argsCons xi (@Term.argsNil sig [()])

/-- Compare zero with the single slot. -/
def test : TermAtom sig [()] := .eq (.var .here) xi

/-- A fixed assignment for the comparison. -/
def atZero : Assignment frame.carrier [()] := .cons 0 .empty

/-- The tuple and the atom refer to exactly the same input value. -/
theorem tuple_iff (w : World frame) :
    Arguments.Evaluates tuple w atZero atZero ↔ test.Holds w atZero := by
  constructor
  · intro h
    exact ⟨(0 : Fin 2), rfl, (0 : Fin 2), h .here, rfl⟩
  · rintro ⟨_, hx, _, h, he⟩
    change (0 : Fin 2) = _ at hx
    subst_vars
    intro s i
    cases i with
    | here => exact h
    | there i => exact nomatch i

/-- Test the same syntactic objects on two real completions. -/
theorem pair :
    ∃ w ∈ presentation.Comp, ∃ z ∈ presentation.Comp,
      Arguments.Evaluates tuple w atZero atZero ∧ ¬ Arguments.Evaluates tuple z atZero atZero ∧
      test.Holds w atZero ∧ ¬ test.Holds z atZero ∧
      (QF.atom ()).Holds (fun _ v => test.Holds v atZero) w ∧
      ¬ (QF.atom ()).Holds (fun _ v => test.Holds v atZero) z := by
  obtain ⟨w, hw, ew⟩ := realizes 0
  obtain ⟨z, hz, ez⟩ := realizes 1
  have h : test.Holds w atZero := (holds_comparison_iff hw 0).mpr ew.symm
  have k : ¬ test.Holds z atZero :=
    fun he => (show (0 : Fin 2) ≠ 1 by decide) (((holds_comparison_iff hz 0).mp he).trans ez)
  exact ⟨w, hw, z, hz, (tuple_iff w).mpr h, fun e => k ((tuple_iff z).mp e), h, k, h, k⟩

/-- The fixed comparison is itself a complete atomic test. -/
theorem exact_leaf : value presentation.Comp (fun w => test.Holds w atZero) =
    some (test.eval presentation.readings atZero) := by
  have h : test.eval presentation.readings atZero = .unknown := eval_comparison 0
  rw [h]
  exact value_comparison 0

end SHIGURE.Observation.QuantifierGap
