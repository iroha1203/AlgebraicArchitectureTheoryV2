import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadoutExamples

/-! # Actual comparison squares with empty carriers and empty sorts

Theorem 7.6 applies to the original Part I total objects from
`SetTotalIsoReadout`. Both endpoint comparisons are supplied by that module's
independent theory and model isomorphisms. The raw state equations retain the
actual compositors through `TotalComparisonData.square_iff`.

## Implementation notes

Identity changes isolate the empty-object cases while retaining the original
endpoint comparisons. In particular, the empty-carrier comparison still swaps
the two sorts. Replacing the second change by this swap violates the theory
equation, so empty carriers do not remove the theory condition.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TotalComparisonSquareEmptyExamples

open CategoryTheory SetTotalIsoExamples SetTotalIsoReadout

/-- Theorem 7.6 input: each endpoint uses the original empty-carrier data. -/
def emptyCarrierComparison : TotalComparisonData setTheorySemantics
    emptyCarrierTotal emptyCarrierTotal emptyCarrierTotal emptyCarrierTotal :=
  ⟨emptyCarrierData, emptyCarrierData⟩

/-- The whole source and target inputs are retained before any square proof. -/
theorem emptyCarrier_data_readout :
    emptyCarrierComparison.source = emptyCarrierData ∧
      emptyCarrierComparison.target = emptyCarrierData := ⟨rfl, rfl⟩

/-- Both actual endpoint arrows retain their entire original base and state maps. -/
theorem emptyCarrier_component_readout :
    TotalModel.theory emptyCarrierComparison.source.toHom = theorySwap.hom ∧
      TotalModel.state emptyCarrierComparison.source.toHom = emptyCarrierStateIso.hom ∧
      TotalModel.theory emptyCarrierComparison.target.toHom = theorySwap.hom ∧
      TotalModel.state emptyCarrierComparison.target.toHom = emptyCarrierStateIso.hom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every original carrier in all four unchanged endpoint objects is empty. -/
theorem emptyCarrier_carriers (s : emptyCarrierTotal.base.signature.SortType) :
    IsEmpty (emptyCarrierTotal.fiber.obj.carrier s) :=
  ⟨fun x => nomatch x⟩

/-- The identity changes satisfy the original theory equation with both sort swaps. -/
theorem emptyCarrier_theory_square :
    emptyCarrierComparison.TheorySquare (𝟙 emptyCarrierTotal) (𝟙 emptyCarrierTotal) := by
  change (𝟙 booleanTheory) ≫ theorySwap.hom = theorySwap.hom ≫ (𝟙 booleanTheory)
  simp only [Category.id_comp, Category.comp_id]

/-- Actual total-category unit laws produce the two raw comparison equations. -/
theorem emptyCarrier_square :
    emptyCarrierComparison.Square (𝟙 emptyCarrierTotal) (𝟙 emptyCarrierTotal) := by
  apply (emptyCarrierComparison.square_iff _ _).2
  change emptyCarrierData.toHom ≫ 𝟙 emptyCarrierTotal =
    𝟙 emptyCarrierTotal ≫ emptyCarrierData.toHom
  simp only [Category.comp_id, Category.id_comp]

/-- The original state equation includes the actual κ and theory-equality transport. -/
theorem emptyCarrier_state_square :
    emptyCarrierComparison.StateSquare (𝟙 emptyCarrierTotal) (𝟙 emptyCarrierTotal)
      emptyCarrier_theory_square := by
  obtain ⟨q, hq⟩ := emptyCarrier_square
  exact hq

/-- The same fixed endpoint data reject identity versus swap already at the theory equation. -/
theorem emptyCarrier_theory_square_failure :
    ¬ emptyCarrierComparison.TheorySquare (𝟙 emptyCarrierTotal) emptyCarrierData.toHom := by
  intro q
  change (𝟙 booleanTheory) ≫ theorySwap.hom = theorySwap.hom ≫ theorySwap.hom at q
  rw [Category.id_comp] at q
  apply theorySwap_nonidentity
  exact q.trans theorySwap.hom_inv_id

/-- Failure concerns these supplied comparisons, even though their actual carriers are empty. -/
theorem emptyCarrier_square_failure :
    ¬ emptyCarrierComparison.Square (𝟙 emptyCarrierTotal) emptyCarrierData.toHom := by
  rintro ⟨q, _⟩
  exact emptyCarrier_theory_square_failure q

/-- The given original comparison arrows therefore fail the actual total square as well. -/
theorem emptyCarrier_total_square_failure :
    emptyCarrierComparison.source.toHom ≫ emptyCarrierData.toHom ≠
      (𝟙 emptyCarrierTotal) ≫ emptyCarrierComparison.target.toHom := by
  intro q
  exact emptyCarrier_square_failure ((emptyCarrierComparison.square_iff _ _).2 q)

/-- Theorem 7.6 input: both endpoints are the unchanged original empty-sort model. -/
def emptySortComparison : TotalComparisonData setTheorySemantics
    emptySortTotal emptySortTotal emptySortTotal emptySortTotal :=
  ⟨emptySortData, emptySortData⟩

/-- The whole independently specified empty-sort source and target inputs are retained. -/
theorem emptySort_data_readout :
    emptySortComparison.source = emptySortData ∧
      emptySortComparison.target = emptySortData := ⟨rfl, rfl⟩

/-- Both empty-sort endpoint arrows retain the whole original base and state comparisons. -/
theorem emptySort_component_readout :
    TotalModel.theory emptySortComparison.source.toHom = emptySortData.theoryIso.hom ∧
      TotalModel.state emptySortComparison.source.toHom = emptySortStateIso.hom ∧
      TotalModel.theory emptySortComparison.target.toHom = emptySortData.theoryIso.hom ∧
      TotalModel.state emptySortComparison.target.toHom = emptySortStateIso.hom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The common original theory really has no sorts; no inhabitation premise is used. -/
theorem emptySort_sorts : IsEmpty emptySortTotal.base.signature.SortType :=
  ⟨fun s => nomatch s⟩

/-- The empty-sort identity changes satisfy the literal theory equation. -/
theorem emptySort_theory_square :
    emptySortComparison.TheorySquare (𝟙 emptySortTotal) (𝟙 emptySortTotal) := by
  change (𝟙 emptySortTotal.base) ≫ emptySortData.theoryIso.hom =
    emptySortData.theoryIso.hom ≫ (𝟙 emptySortTotal.base)
  simp only [Category.id_comp, Category.comp_id]

/-- The actual total-category square holds for the original empty-sort objects. -/
theorem emptySort_square :
    emptySortComparison.Square (𝟙 emptySortTotal) (𝟙 emptySortTotal) := by
  apply (emptySortComparison.square_iff _ _).2
  change emptySortData.toHom ≫ 𝟙 emptySortTotal =
    𝟙 emptySortTotal ≫ emptySortData.toHom
  simp only [Category.comp_id, Category.id_comp]

/-- The actual κ state equation holds on empty sorts with the explicit theory transport. -/
theorem emptySort_state_square :
    emptySortComparison.StateSquare (𝟙 emptySortTotal) (𝟙 emptySortTotal)
      emptySort_theory_square := by
  obtain ⟨q, hq⟩ := emptySort_square
  exact hq

end SHIGURE.SemanticChanges.TotalComparisonSquareEmptyExamples
