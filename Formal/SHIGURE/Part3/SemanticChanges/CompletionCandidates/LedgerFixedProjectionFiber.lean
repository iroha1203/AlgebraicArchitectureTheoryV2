import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCoordinateChart

/-! # The actual fixed-sum-projection fiber is the affine parameter plane

The original six-variable candidate ring is further quotiented by a−1 and
b−1. Evaluation at (1,1,λ,1−λ,μ,−μ) and the residue classes of c and r
give inverse algebra homomorphisms. Thus this is an algebra isomorphism of
the original fiber ring, including over the zero ring.

## Implementation notes

The forward map is the existing lambda/mu point of the six-variable chart.
The inverse is polynomial evaluation at its two surviving coordinates.
Whole inverse proofs use both quotient universal properties, followed by
the polynomial universal property; a point bijection is not substituted
for the algebra isomorphism.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates

open AlgebraicGeometry CategoryTheory MvPolynomial SHIGURE.ConstrainedChanges

variable (R : Type u) [CommRing R]

/-- The equations fixing the original state readout coefficients a and b to one. -/
def ledgerProjectionEquations : Fin 2 → LedgerCoordinateRing R :=
  ![ledgerCoordinate R 0 - 1, ledgerCoordinate R 1 - 1]

/-- The ideal of the original six-coefficient ring imposing the fixed sum projection. -/
def ledgerFixedProjectionIdeal : Ideal (LedgerCoordinateRing R) :=
  Ideal.span (Set.range (ledgerProjectionEquations R))

/-- The actual a=b=1 fiber of the original six-variable quotient. -/
abbrev LedgerFixedProjectionRing := LedgerCoordinateRing R ⧸ ledgerFixedProjectionIdeal R

/-- Each original coefficient is retained as its residue class in the actual fiber ring. -/
def ledgerFixedCoordinate (k : Fin 6) : LedgerFixedProjectionRing R :=
  Ideal.Quotient.mk (ledgerFixedProjectionIdeal R) (ledgerCoordinate R k)

/-- The original two preservation equations hold as equations in the six-variable coordinate ring itself. -/
private theorem ledgerCoordinate_relations :
    ledgerCoordinate R 0 * ledgerCoordinate R 2 + ledgerCoordinate R 1 * ledgerCoordinate R 3 = 1 ∧
      ledgerCoordinate R 0 * ledgerCoordinate R 4 + ledgerCoordinate R 1 * ledgerCoordinate R 5 = 0 := by
  have condition := (ledgerCoordinateCoefficientEquiv R (LedgerCoordinateRing R)
    (AlgHom.id R (LedgerCoordinateRing R))).property
  simpa only [ledgerCoordinateCoefficientEquiv_apply, AlgHom.id_apply] using condition

/-- Each additional defining polynomial is zero in the actual fixed-projection quotient. -/
private theorem ledgerProjectionEquation_zero (k : Fin 2) :
    Ideal.Quotient.mk (ledgerFixedProjectionIdeal R) (ledgerProjectionEquations R k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)

/-- The original coefficient a is one in the fixed-projection fiber. -/
theorem ledgerFixedCoordinate_a : ledgerFixedCoordinate R 0 = 1 := by
  have h := ledgerProjectionEquation_zero R 0
  simpa only [ledgerProjectionEquations, Matrix.cons_val_zero, map_sub, map_one,
    sub_eq_zero, ledgerFixedCoordinate] using h

/-- The original coefficient b is one in the fixed-projection fiber. -/
theorem ledgerFixedCoordinate_b : ledgerFixedCoordinate R 1 = 1 := by
  have h := ledgerProjectionEquation_zero R 1
  change Ideal.Quotient.mk (ledgerFixedProjectionIdeal R) (ledgerCoordinate R 1 - 1) = 0 at h
  simpa only [map_sub, map_one,
    sub_eq_zero, ledgerFixedCoordinate] using h

/-- The original six-variable equations descend through the actual fiber quotient. -/
private theorem ledgerFixedCoordinate_relations :
    ledgerFixedCoordinate R 0 * ledgerFixedCoordinate R 2 +
        ledgerFixedCoordinate R 1 * ledgerFixedCoordinate R 3 = 1 ∧
      ledgerFixedCoordinate R 0 * ledgerFixedCoordinate R 4 +
        ledgerFixedCoordinate R 1 * ledgerFixedCoordinate R 5 = 0 := by
  have h := ledgerCoordinate_relations R
  constructor
  · simpa only [ledgerFixedCoordinate, map_add, map_mul, map_one] using
      congrArg (Ideal.Quotient.mk (ledgerFixedProjectionIdeal R)) h.1
  · simpa only [ledgerFixedCoordinate, map_add, map_mul, map_zero] using
      congrArg (Ideal.Quotient.mk (ledgerFixedProjectionIdeal R)) h.2

/-- The surviving c coordinate determines the original d coordinate. -/
theorem ledgerFixedCoordinate_d : ledgerFixedCoordinate R 3 = 1 - ledgerFixedCoordinate R 2 := by
  have h := (ledgerFixedCoordinate_relations R).1
  rw [ledgerFixedCoordinate_a, ledgerFixedCoordinate_b, one_mul, one_mul] at h
  exact (eq_sub_iff_add_eq).2 (by simpa only [add_comm] using h)

/-- The surviving r coordinate determines the original s coordinate. -/
theorem ledgerFixedCoordinate_s : ledgerFixedCoordinate R 5 = -ledgerFixedCoordinate R 4 := by
  have h := (ledgerFixedCoordinate_relations R).2
  rw [ledgerFixedCoordinate_a, ledgerFixedCoordinate_b, one_mul, one_mul] at h
  have hs : ledgerFixedCoordinate R 5 = 0 - ledgerFixedCoordinate R 4 :=
    (eq_sub_iff_add_eq).2 (by simpa only [add_comm] using h)
  simpa only [zero_sub] using hs

/-- The existing lambda/mu point reads the exact original six coefficient entries. -/
theorem ledgerSplitPoint_coordinate {S : Type u} [CommRing S] [Algebra R S]
    (lam mu : S) (k : Fin 6) :
    ledgerSplitPoint R S lam mu (ledgerCoordinate R k) = (ledgerSplitCoefficients lam mu).val k := by
  have recovered := congrArg (fun c : LedgerCoefficients S => c.val k)
    ((ledgerCoordinateCoefficientEquiv R S).apply_symm_apply (ledgerSplitCoefficients lam mu))
  exact (ledgerCoordinateCoefficientEquiv_apply R S (ledgerSplitPoint R S lam mu) k).symm.trans recovered

/-- Evaluation of the actual fiber at its two independent polynomial parameters. -/
def ledgerFixedProjectionForward :
    LedgerFixedProjectionRing R →ₐ[R] MvPolynomial (Fin 2) R := by
  let f : LedgerCoordinateRing R →ₐ[R] MvPolynomial (Fin 2) R :=
    ledgerSplitPoint R (MvPolynomial (Fin 2) R) (X 0) (X 1)
  have kills : ledgerFixedProjectionIdeal R ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨k, rfl⟩
    change f (ledgerProjectionEquations R k) = 0
    fin_cases k <;> simp [ledgerProjectionEquations, f, ledgerSplitPoint_coordinate, ledgerSplitCoefficients]
  exact Ideal.Quotient.liftₐ (ledgerFixedProjectionIdeal R) f (fun p hp => kills hp)

/-- Evaluation retains the full six-entry lambda/mu presentation of the original quotient. -/
theorem ledgerFixedProjectionForward_coordinate (k : Fin 6) :
    ledgerFixedProjectionForward R (ledgerFixedCoordinate R k) =
      (ledgerSplitCoefficients (X (0 : Fin 2) : MvPolynomial (Fin 2) R) (X 1)).val k := by
  rw [ledgerFixedProjectionForward, ledgerFixedCoordinate, Ideal.Quotient.liftₐ_apply,
    Ideal.Quotient.lift_mk]
  exact ledgerSplitPoint_coordinate R _ _ k

/-- The inverse map inserts the actual residue classes c and r as the two polynomial generators. -/
def ledgerFixedProjectionBackward :
    MvPolynomial (Fin 2) R →ₐ[R] LedgerFixedProjectionRing R :=
  MvPolynomial.aeval ![ledgerFixedCoordinate R 2, ledgerFixedCoordinate R 4]

/-- The inverse reads the two surviving original coefficients, without choosing point values. -/
theorem ledgerFixedProjectionBackward_X (k : Fin 2) :
    ledgerFixedProjectionBackward R (X k) = ![ledgerFixedCoordinate R 2, ledgerFixedCoordinate R 4] k :=
  MvPolynomial.aeval_X _ k

/-- Evaluation followed by insertion fixes the entire polynomial parameter algebra. -/
private theorem ledgerFixedProjection_forward_backward :
    (ledgerFixedProjectionForward R).comp (ledgerFixedProjectionBackward R) =
      AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro k
  change ledgerFixedProjectionForward R (ledgerFixedProjectionBackward R (X k)) = X k
  rw [ledgerFixedProjectionBackward_X]
  fin_cases k
  · change ledgerFixedProjectionForward R (ledgerFixedCoordinate R 2) = X 0
    rw [ledgerFixedProjectionForward_coordinate]
    rfl
  · change ledgerFixedProjectionForward R (ledgerFixedCoordinate R 4) = X 1
    rw [ledgerFixedProjectionForward_coordinate]
    rfl

/-- Insertion followed by evaluation fixes the entire original two-stage quotient algebra. -/
private theorem ledgerFixedProjection_backward_forward :
    (ledgerFixedProjectionBackward R).comp (ledgerFixedProjectionForward R) =
      AlgHom.id R (LedgerFixedProjectionRing R) := by
  apply Ideal.Quotient.algHom_ext R
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inr k => exact Fin.elim0 k
  | inl k =>
    change ledgerFixedProjectionBackward R (ledgerFixedProjectionForward R (ledgerFixedCoordinate R k)) =
      ledgerFixedCoordinate R k
    rw [ledgerFixedProjectionForward_coordinate]
    fin_cases k
    · change ledgerFixedProjectionBackward R (1 : MvPolynomial (Fin 2) R) = ledgerFixedCoordinate R 0
      rw [map_one, ledgerFixedCoordinate_a]
    · change ledgerFixedProjectionBackward R (1 : MvPolynomial (Fin 2) R) = ledgerFixedCoordinate R 1
      rw [map_one, ledgerFixedCoordinate_b]
    · change ledgerFixedProjectionBackward R (X 0) = ledgerFixedCoordinate R 2
      rw [ledgerFixedProjectionBackward_X]
      rfl
    · change ledgerFixedProjectionBackward R (1 - X 0) = ledgerFixedCoordinate R 3
      rw [map_sub, map_one, ledgerFixedProjectionBackward_X, Matrix.cons_val_zero, ledgerFixedCoordinate_d]
    · change ledgerFixedProjectionBackward R (X 1) = ledgerFixedCoordinate R 4
      rw [ledgerFixedProjectionBackward_X]
      rfl
    · change ledgerFixedProjectionBackward R (-X 1) = ledgerFixedCoordinate R 5
      rw [map_neg, ledgerFixedProjectionBackward_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        ledgerFixedCoordinate_s]

/-- The actual a=b=1 fiber of the original six-variable scheme is the affine lambda/mu plane as an R-algebra. -/
def ledgerFixedProjectionAlgEquiv : LedgerFixedProjectionRing R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (ledgerFixedProjectionForward R) (ledgerFixedProjectionBackward R)
    (ledgerFixedProjection_forward_backward R) (ledgerFixedProjection_backward_forward R)

/-- The algebra isomorphism reads every original coordinate in the full lambda/mu parameterization. -/
theorem ledgerFixedProjectionAlgEquiv_coordinate (k : Fin 6) :
    ledgerFixedProjectionAlgEquiv R (ledgerFixedCoordinate R k) =
      (ledgerSplitCoefficients (X (0 : Fin 2) : MvPolynomial (Fin 2) R) (X 1)).val k :=
  ledgerFixedProjectionForward_coordinate R k

/-- The inverse algebra isomorphism returns the original c and r residue classes. -/
theorem ledgerFixedProjectionAlgEquiv_symm_X (k : Fin 2) :
    (ledgerFixedProjectionAlgEquiv R).symm (X k) = ![ledgerFixedCoordinate R 2, ledgerFixedCoordinate R 4] k :=
  ledgerFixedProjectionBackward_X R k

/-- Whole fiber elements, rather than merely points, are recovered by the algebra isomorphism. -/
theorem ledgerFixedProjectionAlgEquiv_left_inv (x : LedgerFixedProjectionRing R) :
    (ledgerFixedProjectionAlgEquiv R).symm (ledgerFixedProjectionAlgEquiv R x) = x :=
  (ledgerFixedProjectionAlgEquiv R).symm_apply_apply x

/-- Whole polynomial parameter expressions are recovered by the inverse algebra isomorphism. -/
theorem ledgerFixedProjectionAlgEquiv_right_inv (p : MvPolynomial (Fin 2) R) :
    ledgerFixedProjectionAlgEquiv R ((ledgerFixedProjectionAlgEquiv R).symm p) = p :=
  (ledgerFixedProjectionAlgEquiv R).apply_symm_apply p

end SHIGURE.SemanticChanges.CompletionCandidates
