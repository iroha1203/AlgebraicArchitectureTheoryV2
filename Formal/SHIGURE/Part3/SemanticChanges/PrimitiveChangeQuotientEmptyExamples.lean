import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeRepresentatives
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadoutExamples

/-! # Independent empty-carrier and empty-sort primitive quotient inputs

Theorem 7.6 applies to the original models with empty carriers or empty sorts.
The primitive inputs below are specified directly, before any total arrow is
read. Their quotient readouts agree with the independently assembled actual
total arrows. With empty carriers, identical state carrier families still
retain the distinct swap and identity arrows of the original theory.

## Implementation notes

The existing original endpoint models are retained in full. Empty elimination
constructs the primitive maps and their equations, rather than recovering an
input from a completed semantic arrow. States over distinct theory arrows
have dependent codomains; the negative example compares their entire carrier
families and separately distinguishes the actual theory and total arrows.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveChangeQuotientEmptyExamples

open CategoryTheory PrimitiveCarrierExamples PrimitiveHorizontalBasicExamples
  SetTotalIsoExamples SetTotalIsoReadout

/-- Construction 7.5 permits an independently specified empty carrier map
along every interpretation of the original two-sort theory. -/
def emptyCarrierOriginal (r : Interpretation booleanTheory booleanTheory) :
    PrimitiveModelMap r emptyCarrierModel emptyCarrierModel :=
  ⟨(fun _ x => nomatch x), {
    total := fun symbol => nomatch symbol
    relation := fun symbol => nomatch symbol
    partialDomain := fun symbol => nomatch symbol
    partialValue := fun symbol => nomatch symbol
    quantity := fun symbol => nomatch symbol }⟩

/-- Theorem 7.6 input: the empty-carrier map is inserted in the same original
primitive quotient used for all independently chosen models. -/
def emptyCarrierClass (r : Interpretation booleanTheory booleanTheory) :
    PrimitiveChangeQuotient emptyCarrierModel emptyCarrierModel :=
  PrimitiveChangeQuotient.mk r (emptyCarrierOriginal r)

/-- The quotient readout preserves the whole original primitive total arrow,
including its original theory component and actual state. -/
theorem emptyCarrier_readout (r : Interpretation booleanTheory booleanTheory) :
    (emptyCarrierClass r).toTotalHom = (emptyCarrierOriginal r).toTotalHom := rfl

/-- The chosen interpretation class remains the entire theory component of
the readout, even though every original carrier is empty. -/
theorem emptyCarrier_theory (r : Interpretation booleanTheory booleanTheory) :
    TotalModel.theory (emptyCarrierClass r).toTotalHom = Theory.ofInterpretation r := rfl

/-- All original empty carrier functions are retained as functions, without
assuming any carrier point exists. -/
theorem emptyCarrier_carrier_family
    (r : Interpretation booleanTheory booleanTheory) :
    (TotalModel.state (emptyCarrierClass r).toTotalHom).hom.onSort =
      (emptyCarrierOriginal r).onSort := rfl

/-- Empty carrier state families agree over all sorts, although their theory
components may differ; no equality of theory arrows is used here. -/
theorem emptyCarrier_state_families_eq
    (r q : Interpretation booleanTheory booleanTheory) :
    (TotalModel.state (emptyCarrierClass r).toTotalHom).hom.onSort =
      (TotalModel.state (emptyCarrierClass q).toTotalHom).hom.onSort := by
  funext s x
  exact nomatch x

/-- The primitive swap readout is the whole actual total arrow constructed
independently from the original empty-carrier model and theory isomorphism. -/
theorem emptyCarrier_swap_readout :
    (emptyCarrierClass swapInterpretation).toTotalHom = emptyCarrierTotalIso.hom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (emptyCarrierClass swapInterpretation).toTotalHom emptyCarrierTotalIso.hom rfl
  simp only [eqToHom_refl, Category.comp_id]
  apply Model.hom_ext
  intro s x
  exact nomatch x

/-- The nonidentity original sort swap survives the primitive quotient. -/
theorem emptyCarrier_swap_theory_nonidentity :
    TotalModel.theory (emptyCarrierClass swapInterpretation).toTotalHom ≠
      𝟙 booleanTheory := theorySwap_nonidentity

/-- Identical empty state families do not identify distinct original theory
arrows in the actual total category. -/
theorem emptyCarrier_swap_total_ne_identity :
    (emptyCarrierClass swapInterpretation).toTotalHom ≠
      (emptyCarrierClass (Interpretation.identity booleanTheory)).toTotalHom := by
  intro same
  apply theorySwap_nonidentity
  exact congrArg TotalModel.theory same

/-- The original primitive quotient also retains the distinct swap and identity
changes, despite equality of their entire empty state carrier families. -/
theorem emptyCarrier_swap_class_ne_identity :
    emptyCarrierClass swapInterpretation ≠
      emptyCarrierClass (Interpretation.identity booleanTheory) := by
  intro same
  exact emptyCarrier_swap_total_ne_identity
    (congrArg PrimitiveChangeQuotient.toTotalHom same)

/-- Construction 7.5 also permits an original map at the independently
specified empty-sort model, for any interpretation of its original theory. -/
def emptySortOriginal (r : Interpretation (theory Empty) (theory Empty)) :
    PrimitiveModelMap r (boolModel Empty) (boolModel Empty) :=
  ⟨(fun s => nomatch s), {
    total := fun symbol => nomatch symbol
    relation := fun symbol => nomatch symbol
    partialDomain := fun symbol => nomatch symbol
    partialValue := fun symbol => nomatch symbol
    quantity := fun symbol => nomatch symbol }⟩

/-- Insert the independently defined empty-sort original primitive map into
the same quotient without a nonempty-sort premise. -/
def emptySortClass (r : Interpretation (theory Empty) (theory Empty)) :
    PrimitiveChangeQuotient (boolModel Empty) (boolModel Empty) :=
  PrimitiveChangeQuotient.mk r (emptySortOriginal r)

/-- The empty-sort readout preserves the whole original primitive total arrow. -/
theorem emptySort_readout (r : Interpretation (theory Empty) (theory Empty)) :
    (emptySortClass r).toTotalHom = (emptySortOriginal r).toTotalHom := rfl

/-- The entire original carrier family is retained even when no sort can be
selected; this is an equality of functions rather than a pointwise premise. -/
theorem emptySort_carrier_family (r : Interpretation (theory Empty) (theory Empty)) :
    (TotalModel.state (emptySortClass r).toTotalHom).hom.onSort =
      (emptySortOriginal r).onSort := rfl

/-- Every original interpretation of this empty primitive vocabulary is
mutually derivable with identity; the equivalence is constructed on primitives. -/
theorem emptySort_interpretation_equivalent
    (r : Interpretation (theory Empty) (theory Empty)) :
    r.Equivalent (Interpretation.identity (theory Empty)) := by
  apply Interpretation.Equivalent.of_translation (by
    funext s
    exact nomatch s)
  apply Translation.Equivalent.of_primitives
  · intro op
    cases op <;> rename_i symbol <;> exact nomatch symbol
  · intro symbol
    exact nomatch symbol
  · intro symbol
    exact nomatch symbol

/-- The arbitrary empty-sort original input gives precisely the independently
assembled original total arrow, retaining both original endpoint models. -/
theorem emptySort_total_readout (r : Interpretation (theory Empty) (theory Empty)) :
    (emptySortClass r).toTotalHom = emptySortTotalIso.hom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (emptySortClass r).toTotalHom emptySortTotalIso.hom
    ((Theory.ofInterpretation_eq_iff r (Interpretation.identity (theory Empty))).2
      (emptySort_interpretation_equivalent r))
  apply Model.hom_ext
  intro s
  exact nomatch s

end SHIGURE.SemanticChanges.PrimitiveChangeQuotientEmptyExamples
