import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticNaturalContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveBasicExamples

/-! # A retained arithmetic Law under reduction modulo two

The proper context removes the observation and retains the nonlinear quantity.
For Proposition 7.9(4) the same supported interpretation replaces that quantity
by its iterate. Its value at one detects the scalar on every coefficient ring.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticNaturalContextExample

open DeclarationContext RealizationFamilies NaturalInterpretationContextExamples
open NaturalInterpretationDegreeExamples (reductionRingHom)
open BoundedPrimitiveBasicExamples (quadraticBounds natural_hasQuadraticBounds)

/-- The state sort retained in the proper context of Construction 7.5. -/
def state : (Selected.signature properContext).SortType := ⟨.state, sort_mem_properContext _⟩

/-- Test the scalar on the selected quantity using the actual Definition 6.1 syntax. -/
def annihilates (n : ℤ) : PolynomialLaw ℤ (Selected.signature properContext) [state] state where
  left := .smul n (PolynomialTerm.quantity (sig := Selected.signature properContext) (Γ := [state])
    ⟨(), by intro impossible; cases impossible⟩ (fun i => .var i.2))
  right := PolynomialTerm.zero (sig := Selected.signature properContext) state

/-- The supported square of Proposition 7.9(4) detects precisely the kernel
of the coefficient map through the quartic replacement of the quantity. -/
theorem annihilates_iff {R : Type} [CommRing R] (b : ℤ →+* R) (n : ℤ) :
    (((fullSelectedModel.baseChange b).interpretationPullback full_supported.restrictedInterpretation).contextRestrict
        properContext_le_full).val.satisfiesLaw (b.comp (RingHom.id ℤ)) (annihilates n) ↔
      b n = 0 := by
  rw [fullSelectedModel.satisfiesLaw_interpretation_context_baseChange_iff
    proper_supported full_supported properContext_le_full properContext_le_full (RingHom.id ℤ) b]
  constructor
  · intro h
    have e := congrFun (h R ⟨fun _ _ => 1⟩) (0 : Fin 1)
    change algebraMap R R (b n) * ((1 : R) ^ 2) ^ 2 = 0 at e
    simpa using e
  · intro hn S _ _ x
    funext j
    change algebraMap R S (b n) * ((x .here (0 : Fin 1)) ^ 2) ^ 2 = 0
    rw [hn, map_zero, zero_mul]

/-- The supported Law fails over the integers before the nonflat specialization. -/
theorem twice_fails :
    ¬ ((fullSelectedModel.interpretationPullback full_supported.restrictedInterpretation).contextRestrict
        properContext_le_full).val.satisfiesLaw (RingHom.id ℤ) (annihilates 2) := by
  have h := annihilates_iff (RingHom.id ℤ) 2
  rw [NaturalModel.baseChange_id] at h
  exact fun e => (by decide : (2 : ℤ) ≠ 0) (h.mp e)

/-- The same retained Law holds on every test algebra after reduction modulo two. -/
theorem twice_after_reduction :
    (((fullSelectedModel.baseChange reductionRingHom).interpretationPullback full_supported.restrictedInterpretation).contextRestrict
        properContext_le_full).val.satisfiesLaw reductionRingHom (annihilates 2) := by
  exact (annihilates_iff reductionRingHom 2).mpr (by decide)

/-- Bounds for the full translation in Proposition 7.9(4). The discarded
observation has a larger bound than either retained nonlinear operation. -/
def replacementBounds : PrimitiveDegreeBounds (Selected.signature (full presentation)) where
  total f := match (f.val : ActualModelExamples.Total) with
    | .mix => 4
    | .zero => 0
    | .observe => 8
  quantity _ := 4

/-- Weight of the nested quantity used as the observation's only argument. -/
private theorem quantity_weight :
    (quadraticBounds.restrict (Selected.names (full presentation))).termWeight
      (full_supported.restrictedInterpretation.translation.operation
        (.quantity ⟨(), Set.mem_univ _⟩)) = 4 := rfl

/-- In the full context the quadratic observation acts on the same quartic argument. -/
private theorem observation_weight :
    (quadraticBounds.restrict (Selected.names (full presentation))).termWeight
      (full_supported.restrictedInterpretation.translation.operation
        (.total ⟨.observe, Set.mem_univ _⟩)) = 8 := by
  exact congrArg (fun n : ℕ => 2 * max n 0) quantity_weight

/-- The original quadratic model and actual supported terms supply the
ambient degree hypothesis, before either coefficient or context restriction. -/
theorem replacement_degree :
    TranslationDegreeAt full_supported.restrictedInterpretation fullSelectedModel replacementBounds := by
  refine TranslationDegreeAt.of_termWeight full_supported.restrictedInterpretation
    fullSelectedModel replacementBounds (quadraticBounds.restrict (Selected.names (full presentation)))
    (natural_hasQuadraticBounds.restrict (Selected.names (full presentation))) ?_ ?_
  · rintro ⟨f, _⟩
    cases f with
    | mix => exact Nat.le_refl 4
    | zero => exact Nat.le_refl 0
    | observe => exact observation_weight.le
  · rintro ⟨⟨⟩, _⟩
    exact quantity_weight.le

/-- The retained quartic family with the extra Law survives reduction,
including every monomial equation on the original translated Law. -/
theorem twice_coefficients_after_reduction :
    ∀ j m, reductionRingHom (MvPolynomial.coeff m
      (properSelectedModel.val.arithmeticResidual (RingHom.id ℤ)
        (translateArithmeticLaw proper_supported.restrictedInterpretation (annihilates 2)) j)) = 0 := by
  apply (fullSelectedModel.bounded_satisfiesLaw_interpretation_context_baseChange_iff
    proper_supported full_supported properContext_le_full properContext_le_full (RingHom.id ℤ)
    reductionRingHom (annihilates 2) replacementBounds replacement_degree).mp
  refine ⟨?_, twice_after_reduction⟩
  exact (((fullSelectedModel.baseChange reductionRingHom).interpretationPullback_hasDegreeBounds_iff
    full_supported.restrictedInterpretation replacementBounds).2
      (replacement_degree.baseChange reductionRingHom)).restrict (Selected.namesOfLE properContext_le_full)

end SHIGURE.PolynomialRealizations.ArithmeticNaturalContextExample
