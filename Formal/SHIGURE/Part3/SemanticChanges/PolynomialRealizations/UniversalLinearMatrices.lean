import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateCoefficientTransport

/-! # Universal matrices with shared fixed components

Only entries at variable sorts are indeterminates. At each shared sort the
matrix is the specified transported identity. Assigning the indeterminates
recovers every fixed matrix, and therefore every fixed natural linear family
on all algebras over the test ring. No primitive-symbol finiteness is needed.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {σ τ : Type u}

/-- The only variables are entries at source sorts outside the shared fixed set. -/
abbrev UniversalMatrixVariable (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ)
    (fixed : Set σ) :=
  Σ s : {s : σ // s ∉ fixed}, Fin (n (sortMap s.val)) × Fin (m s.val)

/-- The polynomial coefficient ring of all variable state entries. -/
abbrev UniversalMatrixRing (R : Type u) [CommRing R] (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ)
    (fixed : Set σ) := MvPolynomial (UniversalMatrixVariable sortMap m n fixed) R

variable {R : Type u} [CommRing R] {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}
  (fixed : Set σ) (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)

/-- The universal matrix fills fixed components with identities before introducing variables. -/
def universalStateMatrix : StateMatrices (UniversalMatrixRing R sortMap m n fixed) sortMap m n := by
  classical
  exact fun s i j => if hs : s ∈ fixed then
    if Fin.cast (ranks s hs) i = j then 1 else 0
    else X ⟨⟨s, hs⟩, i, j⟩

/-- A shared component is the specified Kronecker matrix, with no variable at that sort. -/
theorem universalStateMatrix_mem (s : σ) (hs : s ∈ fixed)
    (i : Fin (n (sortMap s))) (j : Fin (m s)) :
    universalStateMatrix (R := R) fixed ranks s i j =
      if Fin.cast (ranks s hs) i = j then 1 else 0 := by
  simp only [universalStateMatrix, dif_pos hs]

/-- Each variable component reads precisely its original sort, row and column indeterminate. -/
theorem universalStateMatrix_not_mem (s : σ) (hs : s ∉ fixed)
    (i : Fin (n (sortMap s))) (j : Fin (m s)) :
    universalStateMatrix (R := R) fixed ranks s i j = X ⟨⟨s, hs⟩, i, j⟩ := by
  simp only [universalStateMatrix, dif_neg hs]

/-- The universal matrix satisfies every shared identity condition. -/
theorem universalStateMatrix_fixed :
    fixedMatrices fixed ranks (universalStateMatrix (R := R) fixed ranks) := by
  intro s hs i j
  exact universalStateMatrix_mem fixed ranks s hs i j

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Evaluate only the variable entries; the shared identity entries remain fixed. -/
def universalMatrixEvaluation (x : UniversalMatrixVariable sortMap m n fixed → S) :
    StateMatrices S sortMap m n :=
  (universalStateMatrix (R := R) fixed ranks).map (aeval x).toRingHom

/-- The evaluated matrix retains the exact shared identity entries. -/
theorem universalMatrixEvaluation_mem (x : UniversalMatrixVariable sortMap m n fixed → S)
    (s : σ) (hs : s ∈ fixed) (i : Fin (n (sortMap s))) (j : Fin (m s)) :
    universalMatrixEvaluation (R := R) fixed ranks S x s i j =
      if Fin.cast (ranks s hs) i = j then 1 else 0 := by
  rw [universalMatrixEvaluation, StateMatrices.map_apply, universalStateMatrix_mem fixed ranks s hs]
  split_ifs <;> simp only [map_one, map_zero]

/-- Every assigned variable is read back at its original matrix entry. -/
theorem universalMatrixEvaluation_not_mem (x : UniversalMatrixVariable sortMap m n fixed → S)
    (s : σ) (hs : s ∉ fixed) (i : Fin (n (sortMap s))) (j : Fin (m s)) :
    universalMatrixEvaluation (R := R) fixed ranks S x s i j = x ⟨⟨s, hs⟩, i, j⟩ := by
  rw [universalMatrixEvaluation, StateMatrices.map_apply,
    universalStateMatrix_not_mem fixed ranks s hs]
  exact aeval_X _ _

/-- Assignment of the variable entries recovers the entire fixed matrix type. -/
def matrixAssignmentEquiv :
    (UniversalMatrixVariable sortMap m n fixed → S) ≃
      {M : StateMatrices S sortMap m n // fixedMatrices fixed ranks M} where
  toFun x := ⟨universalMatrixEvaluation (R := R) fixed ranks S x,
    fun s hs i j => universalMatrixEvaluation_mem (R := R) fixed ranks S x s hs i j⟩
  invFun M v := M.val v.1.val v.2.1 v.2.2
  left_inv x := by
    funext ⟨⟨s, hs⟩, i, j⟩
    exact universalMatrixEvaluation_not_mem (R := R) fixed ranks S x s hs i j
  right_inv M := by
    classical
    apply Subtype.ext
    funext s i j
    change universalMatrixEvaluation (R := R) fixed ranks S
      (fun v => M.val v.1.val v.2.1 v.2.2) s i j = M.val s i j
    by_cases hs : s ∈ fixed
    · rw [universalMatrixEvaluation_mem (R := R) fixed ranks S _ s hs]
      exact (M.property s hs i j).symm
    · exact universalMatrixEvaluation_not_mem (R := R) fixed ranks S _ s hs i j

/-- Before imposing primitive equations, all fixed natural linear families are already recovered. -/
def universalFixedFamilyEquiv :
    (UniversalMatrixVariable sortMap m n fixed → S) ≃
      {H : NaturalLinearStateFamily S sortMap m n // fixesSharedSorts fixed ranks H} :=
  (matrixAssignmentEquiv (R := R) fixed ranks S).trans (fixedStateMatrixEquiv fixed ranks)

/-- The semantic family is exactly the independently defined matrix evaluator on all test algebras. -/
theorem universalFixedFamilyEquiv_val (x : UniversalMatrixVariable sortMap m n fixed → S) :
    (universalFixedFamilyEquiv (R := R) fixed ranks S x).val =
      (universalMatrixEvaluation (R := R) fixed ranks S x).toNatural := rfl

end SHIGURE.PolynomialRealizations
