import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointFramedProbe
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The polynomial of an intrinsic scalar probe in actual matrix coordinates -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations.EndpointScalarProbe

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
open scoped Matrix BigOperators

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
    (probe : EndpointScalarProbe M N)
    (source : Marked.freeModuleSheaf X m ≅ M)
    (target : Marked.freeModuleSheaf X n ≅ N)

/-- The actual framed input and output functional make one linear
functional on rectangular matrices over the original section ring. -/
def framedMatrixReadout : Matrix (Fin n) (Fin m) Γ(X, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
  let seed := freeModuleSheafSectionsEquiv X ⊤ m
    ((probe.seed ≫ source.inv).val.app (op ⊤) (1 : Γ(X, ⊤)))
  let applySeed : Matrix (Fin n) (Fin m) Γ(X, ⊤) →ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤)) :=
    (LinearMap.applyₗ seed).comp (Matrix.mulVecBilin Γ(X, ⊤) Γ(X, ⊤))
  ((target.hom ≫ probe.readout).val.app (op ⊤)).hom.comp
    ((freeModuleSheafSectionsEquiv X ⊤ n).symm.toLinearMap.comp applySeed)

/-- Applying the matrix functional to the actual chart of a sheaf map
gives exactly the existing framed probe. -/
theorem framedMatrixReadout_apply (h : M ⟶ N) :
    framedMatrixReadout probe source target (freeChartLinearMapMatrixEquiv source target h) =
      probe.framedValue source target h :=
  rfl

/-- Expand a linear probe over a commutative ring in finite matrix units to derive its coordinate
polynomial for Corollary 8.9. -/
private theorem matrixReadout_sum {R : Type*} [CommRing R] {m n : ℕ}
    (readout : Matrix (Fin n) (Fin m) R →ₗ[R] R) (matrix : Matrix (Fin n) (Fin m) R) :
    (∑ i : Fin n, ∑ j : Fin m, matrix i j * readout (Matrix.single i j 1)) = readout matrix := by
  have single (i : Fin n) (j : Fin m) (r : R) :
      readout (Matrix.single i j r) = r * readout (Matrix.single i j 1) := by
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  calc
    (∑ i : Fin n, ∑ j : Fin m, matrix i j * readout (Matrix.single i j 1)) =
        ∑ i : Fin n, ∑ j : Fin m, readout (Matrix.single i j (matrix i j)) :=
      Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => (single i j (matrix i j)).symm))
    _ = readout (∑ i : Fin n, ∑ j : Fin m, Matrix.single i j (matrix i j)) := by
      simp only [map_sum]
    _ = readout matrix := congrArg readout (Matrix.matrix_eq_sum_single matrix).symm

/-- Weight each specified entry variable by the linear probe's value on its matrix unit for the
chart of Corollary 8.9. -/
private def matrixReadoutPolynomial {R : Type u} {Vars : Type v} [CommRing R] {m n : ℕ}
    (readout : Matrix (Fin n) (Fin m) R →ₗ[R] R) (entry : Fin n × Fin m → Vars) :
    MvPolynomial Vars R :=
  ∑ i : Fin n, ∑ j : Fin m, MvPolynomial.C (readout (Matrix.single i j 1)) *
    MvPolynomial.X (entry (i, j))

/-- Use the matrix unit expansion to identify polynomial evaluation at any entry assignment with the
framed probe of Corollary 8.9. -/
private theorem matrixReadoutPolynomial_aeval {R : Type u} {Vars : Type v} [CommRing R] {m n : ℕ}
    (readout : Matrix (Fin n) (Fin m) R →ₗ[R] R) (entry : Fin n × Fin m → Vars)
    (values : Vars → R) :
    MvPolynomial.aeval values (matrixReadoutPolynomial readout entry) =
      readout (Matrix.of (fun i j => values (entry (i, j)))) := by
  unfold matrixReadoutPolynomial
  rw [← matrixReadout_sum readout (Matrix.of (fun i j => values (entry (i, j))))]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let weight : R := readout (Matrix.single i j 1)
  change MvPolynomial.aeval values (MvPolynomial.C weight * MvPolynomial.X (entry (i, j))) =
    values (entry (i, j)) * weight
  rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, MvPolynomial.aeval_X]
  exact mul_comm _ _

variable {Vars : Type v} (entry : Fin n × Fin m → Vars)

/-- Substitute the named rectangular matrix entries into the probe using
the actual values of its linear functional on elementary matrices. -/
def framedCoordinatePolynomial : MvPolynomial Vars Γ(X, ⊤) :=
  matrixReadoutPolynomial (framedMatrixReadout probe source target) entry

/-- The authored scalar probe is evaluated by its actual rectangular
coordinate polynomial at every choice of the matrix entries. -/
theorem framedCoordinatePolynomial_aeval (values : Vars → Γ(X, ⊤)) :
    MvPolynomial.aeval values (framedCoordinatePolynomial probe source target entry) =
      framedMatrixReadout probe source target
        (Matrix.of (fun i j => values (entry (i, j)))) :=
  matrixReadoutPolynomial_aeval (framedMatrixReadout probe source target) entry values

end SHIGURE.PolynomialRealizations.EndpointScalarProbe
