import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialLedgerRuleEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialLedgerSchemePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialLedgerWords
import Mathlib.Tactic.NormNum

/-! # Relative scheme points and the coordinate-swap ledger comparison -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation

open CategoryTheory AlgebraicGeometry
open SHIGURE.SemanticChanges

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra R S]

/-- The actual relative affine scheme of Example 8.7 parametrizes the
independent semantic objects of this instance of Theorem 8.6. -/
def schemeObjects (c : k →+* R) :
    (specOver (k := R) S ⟶ ledgerSchemeOver R) ≃
      SemanticObject (presentation k) ((algebraMap R S).comp c) :=
  (ledgerSchemePoints R (S := S)).trans (objects ((algebraMap R S).comp c))

/-- The fixed-row specialization of the actual rule evaluation satisfies the
full word translation of Example 7.3. -/
theorem fixedRule_word (c : k →+* R) (A : LedgerCandidate R)
    (h : A.val 0 = 1 ∧ A.val 1 = 1)
    (w : @Quiver.Path (Ledger.SplitSort S) (Ledger.splitQuiver S)
      Ledger.SplitSort.state Ledger.SplitSort.state) (x : S × S) :
    let L := (ruleLedger c (ruleObject c A)).val
    Part.map (L.read (S := S)) ((L.split S).run w x) =
      Part.map (α := S) (Ledger.atomicRead S)
        ((Ledger.atomic S).run ((Ledger.translation S).word w) (L.read (S := S) x)) := by
  let wordPreserved (L : LedgerSemantic R) : Prop :=
    Part.map (L.val.read (S := S)) ((L.val.split S).run w x) =
      Part.map (α := S) (Ledger.atomicRead S)
        ((Ledger.atomic S).run ((Ledger.translation S).word w) (L.val.read (S := S) x))
  exact (congrArg wordPreserved (ruleLedger_ruleObject c A)).mpr (fixedLedger_word A h w x)

/-- Over a nonzero ring the zero projection and increments fail the typed
application-preservation Law of the actual compiled presentation. -/
theorem zeroRuleData_rejected (c : k →+* R) [Nontrivial R] :
    ¬ SemanticAdmissible (presentation k) c (encodeData (ledgerDataOfCoefficients R 0)) := by
  exact fun h => zeroLedger_not_preserves R ((encodeData_admissible_iff c _).mp h)

private def leftCandidate : LedgerCandidate ℤ :=
  ⟨fixedLedgerCoefficients ℤ 1 1, (ledger_preserves_iff ℤ _).mp (fixedLedger_preserves ℤ 1 1)⟩

private def rightCandidate : LedgerCandidate ℤ :=
  ⟨fixedLedgerCoefficients ℤ 0 (-1), (ledger_preserves_iff ℤ _).mp (fixedLedger_preserves ℤ 0 (-1))⟩

private def swapMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = j then 0 else 1

private def swapUnit : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := swapMatrix
  inv := swapMatrix
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem ofMatrix_matrix {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    (NaturalLinearMap.ofMatrix M).matrix = M :=
  NaturalLinearMap.matrixEquiv.right_inv M

private def swapComparison : LedgerMatrixComparison ℤ leftCandidate rightCandidate where
  split := swapUnit
  atomic := 1
  atomic_identity := rfl
  projection := by
    simp only [Units.val_one, ledgerDataOfCoefficients, ofMatrix_matrix]
    ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [swapUnit, swapMatrix, leftCandidate, rightCandidate, fixedLedgerCoefficients,
        Matrix.mul_apply, Fin.sum_univ_two]
  inclusion := by
    simp only [Units.val_one, ledgerDataOfCoefficients, ofMatrix_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swapUnit, swapMatrix, leftCandidate, rightCandidate, fixedLedgerCoefficients,
        Matrix.mul_apply, Fin.sum_univ_two]
    all_goals rfl
  compaction := by
    simp only [Units.val_one, ledgerDataOfCoefficients, ofMatrix_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swapUnit, swapMatrix, leftCandidate, rightCandidate, fixedLedgerCoefficients,
        Matrix.mul_apply, Fin.sum_univ_two]
    all_goals rfl

private abbrev cInt := RingHom.id ℤ
private abbrev swapWord := wordComparisons cInt leftCandidate rightCandidate swapComparison

/-- For `p=(1,1)`, the actual matrix letter from `i=(1,0), j=(1,-1)`
to `i'=(0,1), j'=(-1,1)` transposes the split-coordinate basis vectors. -/
theorem swapWord_firstBasis :
    ((PolynomialRules.actualEvaluation (presentation ℤ) cInt).map swapWord).onCarrier
      (S := ℤ) 1 (Pi.single (0 : Fin 2) 1) = Pi.single (1 : Fin 2) 1 := by
  rw [evaluation_wordComparison]
  change (swapMatrix.map (algebraMap ℤ ℤ)).mulVec (Pi.single (0 : Fin 2) 1) =
    Pi.single (1 : Fin 2) 1
  rw [Matrix.mulVec_single_one]
  funext i
  change algebraMap ℤ ℤ (swapMatrix i 0) = (Pi.single (1 : Fin 2) 1 : Fin 2 → ℤ) i
  fin_cases i <;> norm_num [Pi.single_apply, swapMatrix]

/-- The letter has nonidentity action in the evaluator on the split ledger. -/
theorem swapWord_moves_basis :
    ((PolynomialRules.actualEvaluation (presentation ℤ) cInt).map swapWord).onCarrier
      (S := ℤ) 1 (Pi.single (0 : Fin 2) 1) ≠ Pi.single (0 : Fin 2) 1 := by
  rw [swapWord_firstBasis]
  intro h
  have h' := congrFun h (0 : Fin 2)
  norm_num [Pi.single_apply] at h'

end SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation
