import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialComparisonPresentation
import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Evaluation completeness and all linear ledger candidates

Definition 8.5 and Theorem 8.6 are imported with their comparison-word
presentation. This module specializes the coefficient and natural-map descriptions
to Example 8.7. All six coefficients remain variables until the final fixed
projection specialization. No nonzero-ring hypothesis is imposed.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory MvPolynomial AlgebraicGeometry
open SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- Example 8.7: all three natural linear maps are independent semantic data. -/
structure LedgerData where
  projection : NaturalLinearMap R 2 1
  inclusion : NaturalLinearMap R 1 2
  compaction : NaturalLinearMap R 1 2

namespace LedgerData

variable {R}

/-- All-algebra preservation of `apply` and of the empty-word translation of
`compact`. It also states preservation of the linear read map. -/
def Preserves (A : LedgerData R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S]
    (x : Fin 2 → S) (u t : Fin 1 → S),
    A.projection.run (x + A.inclusion.run u) = A.projection.run x + u ∧
    A.projection.run (x + A.compaction.run t) = A.projection.run x

/-- The six extracted coefficients `(a,b,c,d,r,s)` of Example 8.7. -/
def coefficients (A : LedgerData R) : Fin 6 → R :=
  ![A.projection.matrix 0 0, A.projection.matrix 0 1,
    A.inclusion.matrix 0 0, A.inclusion.matrix 1 0,
    A.compaction.matrix 0 0, A.compaction.matrix 1 0]

end LedgerData

/-- All admissible natural linear ledger candidates, independently defined. -/
abbrev LedgerSemantic := {A : LedgerData R // A.Preserves}

/-- Evaluate a full array of ledger coefficients on all test algebras. -/
def ledgerDataOfCoefficients (a : Fin 6 → R) : LedgerData R where
  projection := NaturalLinearMap.ofMatrix (fun _ j => if j = 0 then a 0 else a 1)
  inclusion := NaturalLinearMap.ofMatrix (fun i _ => if i = 0 then a 2 else a 3)
  compaction := NaturalLinearMap.ofMatrix (fun i _ => if i = 0 then a 4 else a 5)

/-- Matrix extraction recovers the supplied entries, by Lemma 8.4's matrix
classification, including over the zero ring. -/
private theorem naturalLinearMap_matrix_ofMatrix {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) : (NaturalLinearMap.ofMatrix M).matrix = M :=
  NaturalLinearMap.matrixEquiv.right_inv M

/-- The six coordinate readouts of the evaluated ledger recover its array.
This is the coefficient API used in the Example 8.7 classification. -/
private theorem ledger_coefficients_ofCoefficients (a : Fin 6 → R) :
    (ledgerDataOfCoefficients R a).coefficients = a := by
  simp only [LedgerData.coefficients, ledgerDataOfCoefficients,
    naturalLinearMap_matrix_ofMatrix]
  funext i
  fin_cases i <;> rfl

/-- The two equations of Example 8.7 are obtained from actual generator preservation. -/
theorem ledger_preserves_iff (a : Fin 6 → R) :
    (ledgerDataOfCoefficients R a).Preserves ↔
      a 0 * a 2 + a 1 * a 3 = 1 ∧ a 0 * a 4 + a 1 * a 5 = 0 := by
  constructor
  · intro h
    have h' := h R (fun _ => 0) (fun _ => 1) (fun _ => 1)
    constructor
    · simpa [ledgerDataOfCoefficients, NaturalLinearMap.ofMatrix,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one] using congrFun h'.1 0
    · simpa [ledgerDataOfCoefficients, NaturalLinearMap.ofMatrix,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one] using congrFun h'.2 0
  · rintro ⟨happly, hcompact⟩ S _ _ x u t
    have ha : algebraMap R S (a 0) * algebraMap R S (a 2) +
        algebraMap R S (a 1) * algebraMap R S (a 3) = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg (algebraMap R S) happly
    have hc : algebraMap R S (a 0) * algebraMap R S (a 4) +
        algebraMap R S (a 1) * algebraMap R S (a 5) = 0 := by
      simpa only [map_add, map_mul, map_zero] using congrArg (algebraMap R S) hcompact
    constructor
    · funext i
      fin_cases i
      simp [ledgerDataOfCoefficients, NaturalLinearMap.ofMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination u 0 * ha
    · funext i
      fin_cases i
      simp [ledgerDataOfCoefficients, NaturalLinearMap.ofMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination t 0 * hc

/-- Every natural ledger candidate has precisely the coefficient normal form. -/
theorem ledger_coefficients_complete (A : LedgerData R) :
    ledgerDataOfCoefficients R A.coefficients = A := by
  rcases A with ⟨p, i, j⟩
  dsimp only [ledgerDataOfCoefficients]
  congr 1
  · apply NaturalLinearMap.matrixEquiv.injective
    change (NaturalLinearMap.ofMatrix _).matrix = p.matrix
    rw [naturalLinearMap_matrix_ofMatrix]
    funext x y
    fin_cases x
    fin_cases y <;> rfl
  · apply NaturalLinearMap.matrixEquiv.injective
    change (NaturalLinearMap.ofMatrix _).matrix = i.matrix
    rw [naturalLinearMap_matrix_ofMatrix]
    funext x y
    fin_cases x <;> fin_cases y <;> rfl
  · apply NaturalLinearMap.matrixEquiv.injective
    change (NaturalLinearMap.ofMatrix _).matrix = j.matrix
    rw [naturalLinearMap_matrix_ofMatrix]
    funext x y
    fin_cases x <;> fin_cases y <;> rfl

/-- Example 8.7: the coefficient equations describe every natural candidate. -/
abbrev LedgerCandidate :=
  {a : Fin 6 → R // a 0 * a 2 + a 1 * a 3 = 1 ∧ a 0 * a 4 + a 1 * a 5 = 0}

/-- Actual evaluation of a coefficient candidate. -/
def ledgerEvaluation (a : LedgerCandidate R) : LedgerSemantic R :=
  ⟨ledgerDataOfCoefficients R a.val, (ledger_preserves_iff R a.val).mpr a.property⟩

/-- The complete candidate classification of Example 8.7 includes the zero ring. -/
theorem ledgerEvaluation_bijective : Function.Bijective (ledgerEvaluation R) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have hc := congrArg (fun A : LedgerSemantic R => A.val.coefficients) h
    simpa only [ledgerEvaluation, ledger_coefficients_ofCoefficients] using hc
  · intro A
    refine ⟨⟨A.val.coefficients, ?_⟩, ?_⟩
    · apply (ledger_preserves_iff R A.val.coefficients).mp
      simpa only [ledger_coefficients_complete] using A.property
    · apply Subtype.ext
      exact ledger_coefficients_complete R A.val

/-- The displayed ideal `(ac+bd-1,ar+bs)` in the six-variable polynomial algebra. -/
def ledgerIdeal : Ideal (MvPolynomial (Fin 6) R) :=
  Ideal.span {X 0 * X 2 + X 1 * X 3 - 1, X 0 * X 4 + X 1 * X 5}

/-- The coordinate algebra representing all six ledger coefficients. -/
abbrev LedgerRing := MvPolynomial (Fin 6) R ⧸ ledgerIdeal R

/-- Example 8.7 has the literal affine scheme specified in the text. -/
def ledgerScheme : Scheme := AlgebraicGeometry.Spec (CommRingCat.of (LedgerRing R))

/-- The class of a generator in the ledger coordinate algebra. -/
def ledgerGenerator (i : Fin 6) : LedgerRing R := Ideal.Quotient.mk _ (X i)

/-- The displayed two-relation quotient classifies coefficient arrays.
Implementation notes: the inverse is the universal polynomial evaluation
factored through the ideal; no values on coefficient-ring points suffice. -/
private def ledgerRingCandidateEquiv {S : Type u} [CommRing S] [Algebra R S] :
    (LedgerRing R →ₐ[R] S) ≃ LedgerCandidate S where
  toFun f := ⟨fun i => f (ledgerGenerator R i), by
    constructor
    · have hm : X 0 * X 2 + X 1 * X 3 - 1 ∈ ledgerIdeal R :=
        Ideal.subset_span (by simp)
      have h := congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      simpa only [ledgerGenerator, map_sub, map_add, map_mul, map_one, map_zero,
        sub_eq_zero] using h
    · have hm : X 0 * X 4 + X 1 * X 5 ∈ ledgerIdeal R :=
        Ideal.subset_span (by simp)
      have h := congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      simpa only [ledgerGenerator, map_add, map_mul, map_zero] using h⟩
  invFun a := Ideal.Quotient.liftₐ (ledgerIdeal R) (MvPolynomial.aeval a.val) (by
    change ledgerIdeal R ≤ RingHom.ker (MvPolynomial.aeval a.val).toRingHom
    rw [ledgerIdeal, Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · change MvPolynomial.aeval a.val (X 0 * X 2 + X 1 * X 3 - 1) = 0
      simpa only [map_sub, map_add, map_mul, MvPolynomial.aeval_X, map_one,
        sub_eq_zero] using a.property.1
    · change MvPolynomial.aeval a.val (X 0 * X 4 + X 1 * X 5) = 0
      simpa only [map_add, map_mul, MvPolynomial.aeval_X] using a.property.2)
  left_inv f := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (AlgHom.congr_fun
      (MvPolynomial.aeval_unique (f.comp (Ideal.Quotient.mkₐ R (ledgerIdeal R)))) p).symm
  right_inv a := by
    apply Subtype.ext
    funext i
    exact MvPolynomial.aeval_X a.val i

/-- The affine point classification of Example 8.7, recording the actual
coefficient readout to identify the representing map. -/
theorem ledgerRing_points {S : Type u} [CommRing S] [Algebra R S] :
    ∃ e : (LedgerRing R →ₐ[R] S) ≃ LedgerSemantic S,
      ∀ f i, (e f).val.coefficients i = f (ledgerGenerator R i) := by
  let e := (ledgerRingCandidateEquiv R (S := S)).trans
    (Equiv.ofBijective (ledgerEvaluation S) (ledgerEvaluation_bijective S))
  refine ⟨e, ?_⟩
  intro f i
  change (ledgerDataOfCoefficients S (fun j => f (ledgerGenerator R j))).coefficients i = _
  rw [ledger_coefficients_ofCoefficients]

/-- Example 8.7's comparison matrices: every invertible pair satisfying all
three squares is retained. -/
structure LedgerMatrixComparison (A B : LedgerCandidate R) where
  split : (Matrix (Fin 2) (Fin 2) R)ˣ
  atomic : (Matrix (Fin 1) (Fin 1) R)ˣ
  atomic_identity : atomic = 1
  projection :
    (↑atomic : Matrix (Fin 1) (Fin 1) R) *
      (ledgerDataOfCoefficients R A.val).projection.matrix =
    (ledgerDataOfCoefficients R B.val).projection.matrix *
      (↑split : Matrix (Fin 2) (Fin 2) R)
  inclusion :
    (↑split : Matrix (Fin 2) (Fin 2) R) *
      (ledgerDataOfCoefficients R A.val).inclusion.matrix =
    (ledgerDataOfCoefficients R B.val).inclusion.matrix *
      (↑atomic : Matrix (Fin 1) (Fin 1) R)
  compaction :
    (↑split : Matrix (Fin 2) (Fin 2) R) *
      (ledgerDataOfCoefficients R A.val).compaction.matrix =
    (ledgerDataOfCoefficients R B.val).compaction.matrix *
      (↑atomic : Matrix (Fin 1) (Fin 1) R)

/-- Natural linear isomorphisms used by the independent semantic comparisons. -/
structure NaturalLinearIso (n : ℕ) where
  hom : NaturalLinearMap R n n
  inv : NaturalLinearMap R n n
  left_inv {S : Type u} [CommRing S] [Algebra R S] (x : Fin n → S) :
    inv.run (hom.run x) = x
  right_inv {S : Type u} [CommRing S] [Algebra R S] (x : Fin n → S) :
    hom.run (inv.run x) = x

/-- Every comparison on the semantic side preserves all three original maps. -/
structure LedgerSemanticComparison (A B : LedgerSemantic R) where
  split : NaturalLinearIso R 2
  atomic : NaturalLinearIso R 1
  atomic_identity {S : Type u} [CommRing S] [Algebra R S] (x : Fin 1 → S) :
    atomic.hom.run x = x
  projection {S : Type u} [CommRing S] [Algebra R S] (x : Fin 2 → S) :
    atomic.hom.run (A.val.projection.run x) = B.val.projection.run (split.hom.run x)
  inclusion {S : Type u} [CommRing S] [Algebra R S] (x : Fin 1 → S) :
    split.hom.run (A.val.inclusion.run x) = B.val.inclusion.run (atomic.hom.run x)
  compaction {S : Type u} [CommRing S] [Algebra R S] (x : Fin 1 → S) :
    split.hom.run (A.val.compaction.run x) = B.val.compaction.run (atomic.hom.run x)

/-- All-algebra linear squares are detected on the standard basis over the
coefficient ring. This is the comparison extraction API of Lemma 8.4. -/
private theorem matrix_square_of_natural {l m n p : ℕ}
    (F : NaturalLinearMap R l m) (G : NaturalLinearMap R m n)
    (H : NaturalLinearMap R l p) (J : NaturalLinearMap R p n)
    (h : ∀ x : Fin l → R, G.run (F.run x) = J.run (H.run x)) :
    G.matrix * F.matrix = J.matrix * H.matrix := by
  change LinearMap.toMatrix' (G.run (S := R)) * LinearMap.toMatrix' (F.run (S := R)) =
    LinearMap.toMatrix' (J.run (S := R)) * LinearMap.toMatrix' (H.run (S := R))
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearMap.ext h)

/-- A matrix square remains a square on every coefficient algebra, because
scalar extension and matrix multiplication commute. -/
private theorem natural_square_of_matrix {l m n p : ℕ}
    (F : NaturalLinearMap R l m) (G : NaturalLinearMap R m n)
    (H : NaturalLinearMap R l p) (J : NaturalLinearMap R p n)
    (h : G.matrix * F.matrix = J.matrix * H.matrix)
    {S : Type u} [CommRing S] [Algebra R S] (x : Fin l → S) :
    G.run (F.run x) = J.run (H.run x) := by
  rw [F.run_eq_mulVec, G.run_eq_mulVec, H.run_eq_mulVec, J.run_eq_mulVec]
  simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]

/-- The forward and inverse matrices of a natural linear isomorphism form a
unit. Both inverse equations are extracted from the actual semantic maps.
Implementation notes: standard-basis extraction fixes both matrices, so the
unit carries no further choice of an inverse. -/
private def naturalLinearIsoUnit {n : ℕ} (f : NaturalLinearIso R n) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := f.hom.matrix
  inv := f.inv.matrix
  val_inv := by
    change LinearMap.toMatrix' (f.hom.run (S := R)) *
      LinearMap.toMatrix' (f.inv.run (S := R)) = 1
    rw [← LinearMap.toMatrix'_comp]
    have h : (f.hom.run (S := R)).comp f.inv.run = LinearMap.id :=
      LinearMap.ext f.right_inv
    rw [h, LinearMap.toMatrix'_id]
  inv_val := by
    change LinearMap.toMatrix' (f.inv.run (S := R)) *
      LinearMap.toMatrix' (f.hom.run (S := R)) = 1
    rw [← LinearMap.toMatrix'_comp]
    have h : (f.inv.run (S := R)).comp f.hom.run = LinearMap.id :=
      LinearMap.ext f.left_inv
    rw [h, LinearMap.toMatrix'_id]

/-- A matrix unit acts as an invertible natural family over every algebra.
Implementation notes: the inverse matrix is the inverse of the unit, so this
construction retains the complete invertible comparison, without choices. -/
private def naturalLinearIsoOfUnit {n : ℕ} (f : (Matrix (Fin n) (Fin n) R)ˣ) :
    NaturalLinearIso R n where
  hom := NaturalLinearMap.ofMatrix (f : Matrix (Fin n) (Fin n) R)
  inv := NaturalLinearMap.ofMatrix (↑(f⁻¹) : Matrix (Fin n) (Fin n) R)
  left_inv {S} _ _ x := by
    change ((↑(f⁻¹) : Matrix (Fin n) (Fin n) R).map (algebraMap R S)).mulVec
      (((f : Matrix (Fin n) (Fin n) R).map (algebraMap R S)).mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  right_inv {S} _ _ x := by
    change ((f : Matrix (Fin n) (Fin n) R).map (algebraMap R S)).mulVec
      (((↑(f⁻¹) : Matrix (Fin n) (Fin n) R).map (algebraMap R S)).mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- The hom of a natural isomorphism determines its inverse by the two inverse
laws. This API supports equality of the full semantic comparisons. -/
private theorem naturalLinearIso_ext {n : ℕ} (A B : NaturalLinearIso R n)
    (h : A.hom = B.hom) : A = B := by
  have hi : A.inv = B.inv := by
    apply NaturalLinearMap.ext
    funext S _ _
    apply LinearMap.ext
    intro x
    calc
      A.inv.run x = A.inv.run (B.hom.run (B.inv.run x)) := by rw [B.right_inv]
      _ = A.inv.run (A.hom.run (B.inv.run x)) := by rw [h]
      _ = B.inv.run x := A.left_inv _
  cases A
  cases B
  cases h
  cases hi
  rfl

/-- Every matrix comparison gives the three original natural squares.
Implementation notes: each square is transported by the matrix extraction
bijection; no special subgroup of invertible matrices is selected. -/
private def ledgerComparisonToSemantic (A B : LedgerCandidate R)
    (f : LedgerMatrixComparison R A B) :
    LedgerSemanticComparison R (ledgerEvaluation R A) (ledgerEvaluation R B) where
  split := naturalLinearIsoOfUnit R f.split
  atomic := naturalLinearIsoOfUnit R f.atomic
  atomic_identity {S} _ _ x := by
    change ((f.atomic : Matrix (Fin 1) (Fin 1) R).map (algebraMap R S)).mulVec x = x
    rw [f.atomic_identity]
    simp only [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  projection x := by
    apply natural_square_of_matrix
    simpa only [naturalLinearIsoOfUnit, naturalLinearMap_matrix_ofMatrix] using f.projection
  inclusion x := by
    apply natural_square_of_matrix
    simpa only [naturalLinearIsoOfUnit, naturalLinearMap_matrix_ofMatrix] using f.inclusion
  compaction x := by
    apply natural_square_of_matrix
    simpa only [naturalLinearIsoOfUnit, naturalLinearMap_matrix_ofMatrix] using f.compaction

/-- Independent natural comparisons recover all invertible matrices and all
three squares. This is the inverse of matrix evaluation in Example 8.7.
Implementation notes: all three squares are read on the standard bases rather
than imposed as new assumptions on the semantic comparison. -/
private def ledgerComparisonToMatrix (A B : LedgerCandidate R)
    (f : LedgerSemanticComparison R (ledgerEvaluation R A) (ledgerEvaluation R B)) :
    LedgerMatrixComparison R A B where
  split := naturalLinearIsoUnit R f.split
  atomic := naturalLinearIsoUnit R f.atomic
  atomic_identity := by
    apply Units.ext
    change LinearMap.toMatrix' (f.atomic.hom.run (S := R)) = 1
    have h : f.atomic.hom.run (S := R) = LinearMap.id := LinearMap.ext f.atomic_identity
    rw [h, LinearMap.toMatrix'_id]
  projection := matrix_square_of_natural R _ _ _ _ f.projection
  inclusion := matrix_square_of_natural R _ _ _ _ f.inclusion
  compaction := matrix_square_of_natural R _ _ _ _ f.compaction

/-- Example 8.7 recovers the full comparison set by matrices on standard bases. -/
theorem ledger_comparisons_complete (A B : LedgerCandidate R) :
    ∃ e : LedgerMatrixComparison R A B ≃
      LedgerSemanticComparison R (ledgerEvaluation R A) (ledgerEvaluation R B),
      ∀ f, (e f).split.hom.matrix = (f.split : Matrix (Fin 2) (Fin 2) R) ∧
        (e f).atomic.hom.matrix = (f.atomic : Matrix (Fin 1) (Fin 1) R) := by
  let e : LedgerMatrixComparison R A B ≃
      LedgerSemanticComparison R (ledgerEvaluation R A) (ledgerEvaluation R B) :=
    { toFun := ledgerComparisonToSemantic R A B
      invFun := ledgerComparisonToMatrix R A B
      left_inv := by
        intro f
        cases f
        dsimp only [ledgerComparisonToMatrix, ledgerComparisonToSemantic]
        congr 1
        · apply Units.ext
          exact naturalLinearMap_matrix_ofMatrix R _
        · apply Units.ext
          exact naturalLinearMap_matrix_ofMatrix R _
      right_inv := by
        intro f
        cases f
        dsimp only [ledgerComparisonToMatrix, ledgerComparisonToSemantic]
        congr 1
        · apply naturalLinearIso_ext
          apply NaturalLinearMap.matrixEquiv.injective
          exact naturalLinearMap_matrix_ofMatrix R _
        · apply naturalLinearIso_ext
          apply NaturalLinearMap.matrixEquiv.injective
          exact naturalLinearMap_matrix_ofMatrix R _ }
  refine ⟨e, ?_⟩
  intro f
  exact ⟨naturalLinearMap_matrix_ofMatrix R _, naturalLinearMap_matrix_ofMatrix R _⟩

/-- Fixing the basis and the read row adds exactly `a=1,b=1`. -/
def fixedLedgerIdeal : Ideal (MvPolynomial (Fin 6) R) :=
  ledgerIdeal R ⊔ Ideal.span {X 0 - 1, X 1 - 1}

/-- The coordinate algebra of the fixed read row. -/
abbrev FixedLedgerRing := MvPolynomial (Fin 6) R ⧸ fixedLedgerIdeal R

/-- Example 8.7: the fixed read row leaves the two free parameters `lam,mu`. -/
theorem fixedLedgerRing_polynomial :
    Nonempty (FixedLedgerRing R ≃ₐ[R] MvPolynomial (Fin 2) R) := by
  let q := Ideal.Quotient.mkₐ R (fixedLedgerIdeal R)
  have vanish (p : MvPolynomial (Fin 6) R) (hp : p ∈ fixedLedgerIdeal R) : q p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have h0 : q (X 0) = 1 := by
    have h := vanish (X 0 - 1) (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    simpa only [map_sub, map_one, sub_eq_zero] using h
  have h1 : q (X 1) = 1 := by
    have h := vanish (X 1 - 1) (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    simpa only [map_sub, map_one, sub_eq_zero] using h
  have h3 : q (X 3) = 1 - q (X 2) := by
    have h := vanish (X 0 * X 2 + X 1 * X 3 - 1)
      (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    simp only [map_sub, map_add, map_mul, map_one, h0, h1, one_mul] at h
    linear_combination h
  have h5 : q (X 5) = -q (X 4) := by
    have h := vanish (X 0 * X 4 + X 1 * X 5)
      (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    simp only [map_add, map_mul, h0, h1, one_mul] at h
    linear_combination h
  let v : Fin 6 → MvPolynomial (Fin 2) R := ![1, 1, X 0, 1 - X 0, X 1, -X 1]
  let f : FixedLedgerRing R →ₐ[R] MvPolynomial (Fin 2) R :=
    Ideal.Quotient.liftₐ (fixedLedgerIdeal R) (MvPolynomial.aeval v) (by
      change fixedLedgerIdeal R ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom
      rw [fixedLedgerIdeal, sup_le_iff]
      constructor
      · rw [ledgerIdeal, Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · change MvPolynomial.aeval v (X 0 * X 2 + X 1 * X 3 - 1) = 0
          simp [v]
        · change MvPolynomial.aeval v (X 0 * X 4 + X 1 * X 5) = 0
          simp [v]
      · rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · change MvPolynomial.aeval v (X 0 - 1) = 0
          simp [v]
        · change MvPolynomial.aeval v (X 1 - 1) = 0
          simp [v])
  let g : MvPolynomial (Fin 2) R →ₐ[R] FixedLedgerRing R :=
    MvPolynomial.aeval ![q (X 2), q (X 4)]
  have hf (i : Fin 6) : f (q (X i)) = v i := MvPolynomial.aeval_X v i
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [g, hf, v]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (q (X i))) = q (X i)
    rw [hf]
    fin_cases i <;> simp [v, g, h0, h1, h3, h5]

/-- The complete fixed-row coefficients, including the compaction kernel. -/
def fixedLedgerCoefficients (lam mu : R) : Fin 6 → R := ![1, 1, lam, 1 - lam, mu, -mu]

/-- No additional coefficients remain after the read row is fixed. -/
theorem fixed_ledger_coefficients_iff (a : LedgerCandidate R) :
    (a.val 0 = 1 ∧ a.val 1 = 1) ↔
      ∃! p : R × R, a.val = fixedLedgerCoefficients R p.1 p.2 := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨(a.val 2, a.val 4), ?_, ?_⟩
    · funext i
      fin_cases i
      · exact ha
      · exact hb
      · rfl
      · have h := a.property.1
        rw [ha, hb, one_mul, one_mul] at h
        change a.val 3 = 1 - a.val 2
        linear_combination h
      · rfl
      · have h := a.property.2
        rw [ha, hb, one_mul, one_mul] at h
        change a.val 5 = -a.val 4
        linear_combination h
    · intro q hq
      apply Prod.ext
      · exact (congrFun hq 2).symm
      · exact (congrFun hq 4).symm
  · rintro ⟨p, hp, _⟩
    constructor
    · exact congrFun hp 0
    · exact congrFun hp 1

/-- The fixed candidate recovers Example 7.3's projection on every operation word,
including all compactions translated to the empty word. -/
theorem fixedLedger_word (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    (Ledger.projection R lam mu).mapState _ (((Ledger.split R lam mu).run w x).get hx) =
      ((Ledger.atomic R).run ((Ledger.translation R).word w) (x.1 + x.2)).get
        (run_dom_forward (Ledger.projection R lam mu) (Ledger.projection_forward R lam mu) w x hx) :=
  Ledger.projection_word R lam mu w x hx


/-- The fixed-row ledger supplies admissible candidates over every ring. -/
theorem fixedLedger_preserves (lam mu : R) :
    (ledgerDataOfCoefficients R (fixedLedgerCoefficients R lam mu)).Preserves := by
  apply (ledger_preserves_iff R _).mpr
  simp [fixedLedgerCoefficients]

/-- A zero projection cannot preserve a nonzero update: the preservation
predicate is nontrivial whenever the coefficient ring is nontrivial. -/
theorem zeroLedger_not_preserves [Nontrivial R] :
    ¬ (ledgerDataOfCoefficients R (fun _ => 0)).Preserves := by
  intro h
  have h' := ((ledger_preserves_iff R (fun _ => 0)).mp h).1
  exact zero_ne_one (by simpa only [zero_mul, zero_add] using h')

end SHIGURE.ConstrainedChanges.PolynomialCandidates
