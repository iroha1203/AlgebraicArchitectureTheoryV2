import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples

/-! # Dropping just the observation while retaining a nonlinear equation -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticRestrictionExample

open RealizationFamilies DeclarationContext NaturalInterpretationContextExamples ArithmeticSupport
  SemanticChanges

/-- Apply the original nonlinear quantity to a doubled input. -/
def law (n : ℤ) : ArithmeticEquation ℤ presentation.signature :=
  ⟨[.state], .state, .quantity () (fun i => .add (.var i.2) (.var i.2)),
    .smul n (.quantity () (fun i => .var i.2))⟩

/-- The observation dropped by this proper context is absent on both sides. -/
theorem retained (n : ℤ) : names (law n) ⊆ properContext.declarations := by
  intro d hd
  change d ≠ .total .observe
  intro h
  subst d
  simp [law, names, symbols, Declaration.sorts] at hd

/-- At the integer model the equation holds at four, and already fails at one
input when the multiplier is two. -/
theorem test (n : ℤ) :
    fullSelectedModel.val.satisfiesLaw (RingHom.id ℤ)
      (ArithmeticSupport.select (U := full presentation) (law n) (Set.subset_univ _)).2.2 ↔
        n = 4 := by
  constructor
  · intro h
    have e := congrFun (h ℤ ⟨fun _ _ => 1⟩) (0 : Fin 1)
    change ((1 : ℤ) + 1) ^ 2 = algebraMap ℤ ℤ n * 1 ^ 2 at e
    norm_num at e
    exact e.symm
  · rintro rfl S _ _ x
    funext j
    change (x .here (0 : Fin 1) + x .here (0 : Fin 1)) ^ 2 =
      algebraMap ℤ S (4 : ℤ) * (x .here (0 : Fin 1)) ^ 2
    norm_num
    ring

/-- No syntactic weakening premise is used to compare the two equations. -/
theorem after_restriction (n : ℤ) :
    fullSelectedModel.val.satisfiesLaw (RingHom.id ℤ)
      (translateArithmeticLaw (SetTheory.contextInterpretation properContext_le_full)
        (ArithmeticSupport.select (law n) (retained n)).2.2) ↔ n = 4 := by
  refine Iff.trans ?_ (test n)
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ => ?_
  let N := fullSelectedModel.val.arithmetic (RingHom.id ℤ) S
  obtain ⟨A, M, e, m⟩ := exists_extension (U := full presentation) N
  exact (raw_satisfies (SetTheory.contextInterpretation properContext_le_full) N _).trans
    (((m.weaken properContext_le_full).satisfies (law n) (retained n)).symm.trans
      (m.satisfies (law n) (Set.subset_univ _)))

/-- Replacing the zero vector at every sort by the all-ones vector breaks
agreement for the same model and carrier comparison. The state coordinate
already detects the discrepancy. -/
theorem matches_test :
    let B := fullSelectedModel.val.toStructure ℤ
    let N := fullSelectedModel.val.arithmetic (RingHom.id ℤ) ℤ
    let altered : CarrierArithmetic ℤ B := { N with zero := fun _ _ => 1 }
    ∃ (A : Structure presentation.signature) (M : CarrierArithmetic ℤ A)
      (e : Selected.CarrierEquiv (full presentation) A.carrier B.carrier),
      Matches M N e ∧ ¬ Matches M altered e := by
  intro B N altered
  obtain ⟨A, M, e, m⟩ := exists_extension (U := full presentation) N
  refine ⟨A, M, e, m, fun a => ?_⟩
  have bad := (m.zero .state (Set.mem_univ _)).symm.trans (a.zero _ _)
  exact (show (0 : ℤ) ≠ 1 by decide) (congrFun bad (0 : Fin 1))

end SHIGURE.PolynomialRealizations.ArithmeticRestrictionExample
