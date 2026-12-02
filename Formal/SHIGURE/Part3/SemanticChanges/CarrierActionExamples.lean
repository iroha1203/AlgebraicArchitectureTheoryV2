import Formal.SHIGURE.Part2.Realizations.Examples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport

/-!
# Carrier actions on the three-state permutation model

At each index of the chain `0 ≤ 1 ≤ 2`, the two sorts have the single
permutation carrier of the Part II binary-operation example. Reindexing
therefore identifies carriers for either choice of sort map. The identity
choice respects theory identities and composition, while swapping the two
sorts sends the identity at index zero to a map moving the first sort.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.CarrierActionExamples

noncomputable section

open RealizationExamples

/-- Read the signature presented by a coefficient realization mode. -/
private abbrev modeSignature {base : CoefficientRing} {T : RealizationTheory}
    (_mode : CoefficientRealizationMode base T) := T.signature

/-- Use the binary operation on the three states at the integer coefficient algebra. -/
abbrev permutationRule := (threeStatePermutationMode integers).rule integerAlgebra

/-- The theory action takes each index to the actual category of preserving
permutation families and each restriction to its identity functor. -/
def permutationSemantics : TheorySemantics.{0,0,0,0} (Fin 3) :=
  ((Functor.const (Fin 3)ᵒᵖ).obj (Cat.of permutationRule.Category)).toPseudoFunctor'

/-- The two endpoint signatures have no common named declarations. -/
private def emptyVocabulary : Signature where
  SortType := Empty
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Embed the empty declaration vocabulary into a given signature. -/
private def emptyNames (S : Signature) : SignatureNames emptyVocabulary S where
  onSort := Empty.elim
  onTotal := Empty.elim
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Empty name assignments embed all five families of declarations. -/
private theorem emptyNames_inclusion (S : Signature) : (emptyNames S).IsInclusion := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro s; exact nomatch s

/-- The displayed rule and its empty shared signature stay fixed as the
function on the two sort names varies. -/
def permutationRules (σ : Bool → Bool) : TheoryCarrierRules permutationSemantics where
  carrier := (threeStatePermutationMode integers).Carrier integerAlgebra
  signature _ := modeSignature (threeStatePermutationMode integers)
  models _ := (threeStatePermutationMode integers).Object integerAlgebra
  rule _ := permutationRule
  fiber _ := rfl
  onSort _ := σ
  shared _ _ := ⟨emptyVocabulary, emptyNames _, emptyNames _⟩
  closed _ _ := ⟨emptyNames_inclusion _, emptyNames_inclusion _⟩

/-- The unique permutation carrier supplies the required pullback equality
even when the named target sort changes. Both fixed conditions range over
the empty shared signature. -/
def permutationReindexing (σ : Bool → Bool) : (permutationRules σ).Reindexing where
  carrierEq _ _ _ := rfl
  fixed _ _ _ _ hs := by
    obtain ⟨s, _⟩ := hs
    exact nomatch s
  fixedMaps := by
    rintro i k A B h s ⟨name, _⟩
    exact Empty.elim name

/-- Constant identity restriction preserves every permutation map. Its unit
and composition comparisons act on both sorts by the identity permutation. -/
theorem identity_carrier_action : (permutationRules id).CarrierAction (permutationReindexing id) where
  sort_id _ _ := rfl
  sort_comp _ _ _ := rfl
  pull_map := by
    intro i k f A B h s
    change (show permutationRule.Category from A) ⟶ (show permutationRule.Category from B) at h
    change h.val s ≫ 𝟙 _ = 𝟙 _ ≫ h.val s
    simp only [Category.comp_id, Category.id_comp]
  unit := by
    intro i A s
    exact ⟨rfl, rfl⟩
  composition := by
    intro i k l f g A s
    exact ⟨rfl, rfl⟩

/-- The swap fails the carrier-action identity law at the first sort even
though its raw reindexing satisfies the same carrier and fixed conditions. -/
theorem swap_rejects_carrier_action :
    ¬ (permutationRules Bool.not).CarrierAction (permutationReindexing Bool.not) := by
  intro h
  have bad : true = false := h.sort_id (0 : Fin 3) false
  cases bad

end

end SHIGURE.SemanticChanges.CarrierActionExamples
