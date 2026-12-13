import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramLedgerExamples

/-! # Original ledger primitive values used by the coordinate comparison -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open LedgerWholeComparisons

/-- The actual split update reads the original coefficients of the splitting
direction on every coefficient algebra. -/
theorem ledgerSwap_splitApply_value (lam : ℤ) (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun s : LedgerSort => Fin (ledgerRank s) → S) [.split, .parameter]) :
    ((ledgerNaturalModel (ledgerSplitData lam 0)).evaluate S).obj.total .splitApply xs =
      (fun j : Fin 2 => (xs .here) j) + ![algebraMap ℤ S lam * (xs (.there .here)) (0 : Fin 1),
        algebraMap ℤ S (1 - lam) * (xs (.there .here)) (0 : Fin 1)] := by
  change (fun j : Fin 2 => (xs .here) j) + (fun j : Fin 2 =>
    (ledgerRawOfCoefficients (ledgerSplitCoefficients lam 0).val).i.app S
      (fun _ => (xs (.there .here)) (0 : Fin 1)) ⟨j⟩) = _
  exact congrArg (fun direction : Fin 2 → S => (fun j : Fin 2 => (xs .here) j) + direction)
    (ledger_i_app (ledgerSplitCoefficients lam 0).val S ((xs (.there .here)) (0 : Fin 1)))

/-- Both original comparison endpoints have the same zero compaction direction. -/
theorem ledgerSwap_splitCompact_value (lam : ℤ) (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun s : LedgerSort => Fin (ledgerRank s) → S) [.split, .parameter]) :
    ((ledgerNaturalModel (ledgerSplitData lam 0)).evaluate S).obj.total .splitCompact xs =
      xs .here := by
  change (fun j : Fin 2 => (xs .here) j) + (fun j : Fin 2 =>
    (ledgerRawOfCoefficients (ledgerSplitCoefficients lam 0).val).j.app S
      (fun _ => (xs (.there .here)) (0 : Fin 1)) ⟨j⟩) = _
  rw [ledger_j_app]
  funext j
  fin_cases j <;> simp [ledgerSplitCoefficients]

/-- The actual projection primitive reads the sum of the original two split coordinates. -/
theorem ledgerSwap_project_value (lam : ℤ) (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun s : LedgerSort => Fin (ledgerRank s) → S) [.split]) :
    ((ledgerNaturalModel (ledgerSplitData lam 0)).evaluate S).obj.total .project xs =
      (fun _ : Fin 1 => (xs .here) (0 : Fin 2) + (xs .here) (1 : Fin 2)) := by
  funext j
  change Fin 1 at j
  have only : j = 0 := Subsingleton.elim _ _
  subst j
  change (ledgerSplitData lam 0).val.read S (xs .here) = (xs .here) (0 : Fin 2) + (xs .here) (1 : Fin 2)
  exact ledgerSplit_nativeArrow_state lam 0 S (xs .here)

/-- The original split observation reads the same full scalar sum on every
coefficient algebra. -/
theorem ledgerSwap_splitRead_value (lam : ℤ) (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun s : LedgerSort => Fin (ledgerRank s) → S) [.split]) :
    ((ledgerNaturalModel (ledgerSplitData lam 0)).evaluate S).obj.quantity .splitRead xs =
      (fun _ : Fin 1 => (xs .here) (0 : Fin 2) + (xs .here) (1 : Fin 2)) := by
  funext j
  change Fin 1 at j
  have only : j = 0 := Subsingleton.elim _ _
  subst j
  change (ledgerSplitData lam 0).val.read S (xs .here) = (xs .here) (0 : Fin 2) + (xs .here) (1 : Fin 2)
  exact ledgerSplit_nativeArrow_state lam 0 S (xs .here)

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end
