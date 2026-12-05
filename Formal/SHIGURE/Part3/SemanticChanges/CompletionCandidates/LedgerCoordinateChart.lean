import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart

/-! # The six-coefficient scheme of independent ledger candidates

The two original scalar equations define an ordinary polynomial quotient.
Its points over every coefficient algebra recover all three independent
natural linear maps and their actual native ledger arrows.

## Implementation notes

The established polynomial chart has six coordinates and no inverse
coordinates. Its ambient index is `Fin 6 ⊕ Fin 0`, so there are exactly six
variables. The existing whole chart and matrix equivalences are composed.
No field assumption or nonzero-ring hypothesis is used.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates

open AlgebraicGeometry CategoryTheory MvPolynomial SHIGURE.ConstrainedChanges

variable (R : Type u) [CommRing R]

/-- Example 8.7's original six coefficients and two preservation equations, without a chosen projection. -/
def ledgerEvaluationChart : PolynomialEvaluationChart R where
  coordinateCount := 6
  equationCount := 2
  unitCount := 0
  equation := ![X (0 : Fin 6) * X 2 + X 1 * X 3 - 1, X (0 : Fin 6) * X 4 + X 1 * X 5]
  unitValue j := Fin.elim0 j

/-- The original polynomial quotient R[a,b,c,d,r,s]/(ac+bd−1,ar+bs). -/
abbrev LedgerCoordinateRing := (ledgerEvaluationChart R).CoordinateRing

/-- The actual affine scheme of all six-coefficient candidates. -/
def ledgerCoordinateScheme : Scheme.{u} := (ledgerEvaluationChart R).scheme

/-- Each named original coefficient is its actual residue class in the coordinate ring. -/
def ledgerCoordinate (k : Fin 6) : LedgerCoordinateRing R :=
  Ideal.Quotient.mk (ledgerEvaluationChart R).equationIdeal (X (Sum.inl k))

variable {S : Type u} [CommRing S] [Algebra R S]

/-- The existing chart's independent point condition is exactly the two original ledger scalar equations. -/
theorem ledgerEvaluationChart_condition (x : Fin 6 → S) :
    (ledgerEvaluationChart R).PointCondition x ↔
      x 0 * x 2 + x 1 * x 3 = 1 ∧ x 0 * x 4 + x 1 * x 5 = 0 := by
  simp only [PolynomialEvaluationChart.PointCondition, ledgerEvaluationChart,
    Fin.forall_fin_two, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_mul, map_one,
    MvPolynomial.aeval_X, sub_eq_zero]

/-- The chart point and the original independent six-coefficient solution retain the same entire tuple. -/
def ledgerChartCoefficientEquiv :
    (ledgerEvaluationChart R).Point (R := S) ≃ LedgerCoefficients S where
  toFun x := ⟨x.val, (ledgerEvaluationChart_condition R x.val).1 x.property⟩
  invFun x := ⟨x.val, (ledgerEvaluationChart_condition R x.val).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (S)

/-- Every point of the actual quotient and every independent coefficient solution recover one another. -/
def ledgerCoordinateCoefficientEquiv :
    (LedgerCoordinateRing R →ₐ[R] S) ≃ LedgerCoefficients S :=
  (ledgerEvaluationChart R).pointEquiv.trans (ledgerChartCoefficientEquiv R)

/-- The entire represented semantic object consists of all three independently defined natural linear maps. -/
def ledgerCoordinatePointEquiv :
    (LedgerCoordinateRing R →ₐ[R] S) ≃ LedgerLinearData S :=
  (ledgerCoordinateCoefficientEquiv R S).trans (ledgerLinearEquiv (R := S))

/-- Reading a coefficient solution returns the actual image of the original quotient coordinate. -/
theorem ledgerCoordinateCoefficientEquiv_apply (f : LedgerCoordinateRing R →ₐ[R] S) (k : Fin 6) :
    (ledgerCoordinateCoefficientEquiv R S f).val k = f (ledgerCoordinate R k) := rfl

/-- The represented independent maps are the established all-algebra evaluation of all six coordinate values. -/
theorem ledgerCoordinatePointEquiv_raw (f : LedgerCoordinateRing R →ₐ[R] S) :
    (ledgerCoordinatePointEquiv R S f).val =
      ledgerRawOfCoefficients (fun k => f (ledgerCoordinate R k)) := rfl

/-- Extracting every original matrix entry from a represented candidate returns its quotient coordinate. -/
theorem ledgerCoordinatePointEquiv_coefficients (f : LedgerCoordinateRing R →ₐ[R] S) (k : Fin 6) :
    ledgerRawCoefficients (ledgerCoordinatePointEquiv R S f).val k = f (ledgerCoordinate R k) := by
  rw [ledgerCoordinatePointEquiv_raw, ledgerRawCoefficients_of]

/-- The inverse point recovers the original entries of every independent admissible triple. -/
theorem ledgerCoordinatePointEquiv_symm_coordinate (D : LedgerLinearData S) (k : Fin 6) :
    (ledgerCoordinatePointEquiv R S).symm D (ledgerCoordinate R k) = ledgerRawCoefficients D.val k := by
  have recovered := congrArg (fun E : LedgerLinearData S => ledgerRawCoefficients E.val k)
    ((ledgerCoordinatePointEquiv R S).apply_symm_apply D)
  exact (ledgerCoordinatePointEquiv_coefficients R S
    ((ledgerCoordinatePointEquiv R S).symm D) k).symm.trans recovered

/-- The quotient point correspondence has a whole inverse on the original homomorphisms. -/
theorem ledgerCoordinatePointEquiv_left_inv (f : LedgerCoordinateRing R →ₐ[R] S) :
    (ledgerCoordinatePointEquiv R S).symm (ledgerCoordinatePointEquiv R S f) = f :=
  (ledgerCoordinatePointEquiv R S).symm_apply_apply f

/-- The quotient point correspondence recovers the whole independently supplied natural linear triple. -/
theorem ledgerCoordinatePointEquiv_right_inv (D : LedgerLinearData S) :
    ledgerCoordinatePointEquiv R S ((ledgerCoordinatePointEquiv R S).symm D) = D :=
  (ledgerCoordinatePointEquiv R S).apply_symm_apply D

/-- Every represented point gives the actual native state projection on each algebra over its coefficient ring. -/
theorem ledgerCoordinatePoint_nativeArrow_state (f : LedgerCoordinateRing R →ₐ[R] S)
    (T : Type u) [CommRing T] [Algebra S T] (v : Fin 2 → T) :
    ((ledgerCoordinatePointEquiv R S f).nativeArrow T).hom.onSort
        CopyingProjectionExamples.SortName.state v =
      algebraMap S T (f (ledgerCoordinate R 0)) * v 0 +
        algebraMap S T (f (ledgerCoordinate R 1)) * v 1 := by
  change (ledgerCoordinatePointEquiv R S f).val.read T v = _
  rw [ledgerCoordinatePointEquiv_raw]
  exact ledger_p_app _ T v

/-- The represented actual arrow fixes the original parameter carrier. -/
theorem ledgerCoordinatePoint_nativeArrow_parameter (f : LedgerCoordinateRing R →ₐ[R] S)
    (T : Type u) [CommRing T] [Algebra S T] (a : T) :
    ((ledgerCoordinatePointEquiv R S f).nativeArrow T).hom.onSort
      CopyingProjectionExamples.SortName.parameter a = a := rfl

/-- The represented actual arrow fixes the original observed-value carrier. -/
theorem ledgerCoordinatePoint_nativeArrow_value (f : LedgerCoordinateRing R →ₐ[R] S)
    (T : Type u) [CommRing T] [Algebra S T] (a : T) :
    ((ledgerCoordinatePointEquiv R S f).nativeArrow T).hom.onSort
      CopyingProjectionExamples.SortName.value a = a := rfl

/-- Existence of a quotient point with given coordinates is precisely actual all-algebra ledger admissibility. -/
theorem ledgerCoordinate_exists_iff (x : Fin 6 → S) :
    (∃ f : LedgerCoordinateRing R →ₐ[R] S, ∀ k, f (ledgerCoordinate R k) = x k) ↔
      (ledgerRawOfCoefficients x).Admissible := by
  constructor
  · rintro ⟨f, values⟩
    apply (ledger_admissible_iff x).2
    have condition := (ledgerCoordinateCoefficientEquiv R S f).property
    have coords : (ledgerCoordinateCoefficientEquiv R S f).val = x := by
      funext k
      exact (ledgerCoordinateCoefficientEquiv_apply R S f k).trans (values k)
    rwa [coords] at condition
  · intro admissible
    let c : LedgerCoefficients S := ⟨x, (ledger_admissible_iff x).1 admissible⟩
    refine ⟨(ledgerCoordinateCoefficientEquiv R S).symm c, ?_⟩
    intro k
    have recovered := congrArg (fun y : LedgerCoefficients S => y.val k)
      ((ledgerCoordinateCoefficientEquiv R S).apply_symm_apply c)
    exact (ledgerCoordinateCoefficientEquiv_apply R S
      ((ledgerCoordinateCoefficientEquiv R S).symm c) k).symm.trans recovered

/-- The full two-parameter positive family is an actual point of the original six-variable quotient over every algebra. -/
def ledgerSplitPoint (lam mu : S) : LedgerCoordinateRing R →ₐ[R] S :=
  (ledgerCoordinateCoefficientEquiv R S).symm (ledgerSplitCoefficients lam mu)

/-- Every original lambda/mu candidate is recovered as the same independent native semantic triple. -/
theorem ledgerSplitPoint_data (lam mu : S) :
    ledgerCoordinatePointEquiv R S (ledgerSplitPoint R S lam mu) = ledgerSplitData lam mu :=
  congrArg (ledgerLinearEquiv (R := S))
    ((ledgerCoordinateCoefficientEquiv R S).apply_symm_apply (ledgerSplitCoefficients lam mu))

/-- The represented positive family's actual native arrow is the original sum projection, on all coefficient algebras. -/
theorem ledgerSplitPoint_nativeArrow_state (lam mu : S)
    (T : Type u) [CommRing T] [Algebra S T] (v : Fin 2 → T) :
    ((ledgerCoordinatePointEquiv R S (ledgerSplitPoint R S lam mu)).nativeArrow T).hom.onSort
      CopyingProjectionExamples.SortName.state v = v 0 + v 1 := by
  rw [ledgerSplitPoint_data]
  exact ledgerSplit_nativeArrow_state lam mu T v

/-- The original integer negative triple is not the coordinate tuple of any actual quotient point. -/
theorem ledgerBadInteger_no_coordinatePoint :
    ¬ ∃ f : LedgerCoordinateRing ℤ →ₐ[ℤ] ℤ,
      ∀ k, f (ledgerCoordinate ℤ k) = ledgerBadIntegerCoefficients k := by
  intro point
  exact ledgerBadInteger_not_admissible
    ((ledgerCoordinate_exists_iff ℤ ℤ ledgerBadIntegerCoefficients).1 point)

end SHIGURE.SemanticChanges.CompletionCandidates
