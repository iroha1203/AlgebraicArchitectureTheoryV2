import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialLedgerPrimitiveReadouts
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialLedgerSwapState

/-! # The genuine native comparison of two original ledger models -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open LedgerWholeComparisons

/-- Exchange the split coordinates of the existing ledger with direction e₀
to obtain the native comparison to the existing ledger with direction e₁. -/
def ledgerSwapModelIso :
    NaturalLinearModelIso (ledgerNaturalModel (ledgerSplitData (1 : ℤ) 0))
      (ledgerNaturalModel (ledgerSplitData (0 : ℤ) 0)) where
  toNaturalLinearStateIso := ledgerSwapStateIso
  total_comm S _ _ op xs := by
    change ledgerSwapStateFamily.app S _
        (((ledgerNaturalModel (ledgerSplitData (1 : ℤ) 0)).evaluate S).obj.total op xs) =
      ((ledgerNaturalModel (ledgerSplitData (0 : ℤ) 0)).evaluate S).obj.total op
        (xs.map (ledgerSwapStateFamily.app S))
    cases op with
    | splitApply =>
      simp only [ledgerSwap_splitApply_value, ledgerSwapStateFamily_split,
        Assignment.map_apply, ledgerSwapStateFamily_parameter, sub_self, sub_zero,
        map_one, map_zero, one_mul, zero_mul]
      change ledgerSplitSwap
          ((fun j : Fin 2 => (xs .here) j) + ![(xs (.there .here)) (0 : Fin 1), 0]) =
        (fun j : Fin 2 => ledgerSplitSwap (xs .here) j) +
          ![0, (xs (.there .here)) (0 : Fin 1)]
      funext j
      fin_cases j <;> simp [ledgerSplitSwap]
    | splitCompact =>
      simp only [ledgerSwap_splitCompact_value, ledgerSwapStateFamily_split, Assignment.map_apply]
      rfl
    | singleApply => rfl
    | project =>
      simp only [ledgerSwap_project_value,
        Assignment.map_apply, ledgerSwapStateFamily_split, ledgerSplitSwap]
      exact funext fun _ => add_comm _ _
  quantity_comm S _ _ quant xs := by
    change ledgerSwapStateFamily.app S _
        (((ledgerNaturalModel (ledgerSplitData (1 : ℤ) 0)).evaluate S).obj.quantity quant xs) =
      ((ledgerNaturalModel (ledgerSplitData (0 : ℤ) 0)).evaluate S).obj.quantity quant
        (xs.map (ledgerSwapStateFamily.app S))
    cases quant with
    | splitRead =>
      simp only [ledgerSwap_splitRead_value,
        Assignment.map_apply, ledgerSwapStateFamily_split, ledgerSplitSwap]
      exact funext fun _ => add_comm _ _
    | singleRead => rfl

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end
