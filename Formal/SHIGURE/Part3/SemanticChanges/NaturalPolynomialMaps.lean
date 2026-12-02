import Formal.SHIGURE.Part2.QuantityTransport.ScalarOperations
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Generalized-element extraction of polynomial maps and linear matrices

The semantic input consists of natural maps on every test algebra. Polynomial
coefficients and matrices are read from these maps, rather than included in the
input. This is the extraction used in Lemma 8.4 and Theorem 7.8.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open scoped BigOperators

open Quantities

/-- A natural scalar operation with small coordinate indices and arbitrary
coefficient/test rings in `Type u`. The coordinate universe is independent of
the coefficient universe, as required for `Fin m` over an arbitrary ring. -/
@[ext]
structure NaturalScalarOperation (R : Type u) [CommRing R] (I : Type) where
  run {S : Type u} [CommRing S] [Algebra R S] : (I → S) → S
  natural {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (x : I → S) : f (run x) = run (fun i => f (x i))

namespace NaturalScalarOperation

variable {R : Type u} [CommRing R] {I : Type}

/-- Lift only the input indices to use Part 2's equal-universe scalar-operation API. -/
def toScalarOperation (F : NaturalScalarOperation R I) : ScalarOperation R (ULift.{u} I) where
  run {S} _ _ x := F.run (S := S) (fun i => x (ULift.up i))
  natural f x := F.natural f (fun i => x (ULift.up i))

/-- The inverse transport forgets the lift on coordinate indices. -/
def ofScalarOperation (F : ScalarOperation R (ULift.{u} I)) : NaturalScalarOperation R I where
  run {S} _ _ x := F.run (R := S) (fun i => x i.down)
  natural f x := F.natural f (fun i => x i.down)

/-- The small-coordinate interface retains exactly the existing natural scalar operations. -/
def scalarOperationEquiv : NaturalScalarOperation R I ≃ ScalarOperation R (ULift.{u} I) where
  toFun := toScalarOperation
  invFun := ofScalarOperation
  left_inv := by
    intro F
    rfl
  right_inv := by
    intro F
    rfl

/-- Extract the polynomial at the universal tuple over the unchanged coefficient ring. -/
def coefficients (F : NaturalScalarOperation R I) : MvPolynomial I R :=
  F.run (S := MvPolynomial I R) MvPolynomial.X

/-- Ordinary polynomial evaluation is a natural operation on every test algebra. -/
def evaluate (p : MvPolynomial I R) : NaturalScalarOperation R I where
  run {_S} _ _ x := MvPolynomial.aeval x p
  natural f x := MvPolynomial.comp_aeval_apply x f p

/-- Coefficient extraction agrees with the Part 2 polynomial-operation equivalence,
with input-variable renaming along `ULift.down`. -/
theorem coefficients_eq_part2 (F : NaturalScalarOperation R I) :
    F.coefficients = MvPolynomial.rename ULift.down (operationPolynomial F.toScalarOperation) := by
  simpa only [coefficients, operationPolynomial, toScalarOperation, MvPolynomial.rename_X]
    using (F.natural (MvPolynomial.rename (R := R) ULift.down)
      (fun i : I => MvPolynomial.X (ULift.up.{u} i))).symm

/-- Restriction to algebras over the new coefficient ring, retaining every natural map. -/
def changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalScalarOperation R I) : NaturalScalarOperation R' I :=
  ofScalarOperation (F.toScalarOperation.changeBase f)

end NaturalScalarOperation

/-- Natural vector-valued operations, with one independent scalar operation per output. -/
abbrev NaturalPolynomialMap (R : Type u) [CommRing R] (I O : Type) :=
  O → NaturalScalarOperation R I

namespace NaturalPolynomialMap

variable {R : Type u} [CommRing R] {I O : Type}

/-- Read each output at the universal tuple in the polynomial algebra. -/
def coefficients (F : NaturalPolynomialMap R I O) : O → MvPolynomial I R :=
  fun i => (F i).coefficients

/-- Evaluate a coordinate polynomial family on every coefficient algebra. -/
def evaluate (p : O → MvPolynomial I R) : NaturalPolynomialMap R I O :=
  fun i => NaturalScalarOperation.evaluate (p i)

/-- Lemma 8.4, polynomial part. Coefficients are taken over the original arbitrary ring. -/
def coefficientEquiv : NaturalPolynomialMap R I O ≃ (O → MvPolynomial I R) where
  toFun := coefficients
  invFun := evaluate
  left_inv := by
    intro F
    funext i
    apply NaturalScalarOperation.ext
    funext S _ _ x
    simpa only [MvPolynomial.aeval_X] using (F i).natural (MvPolynomial.aeval x) MvPolynomial.X
  right_inv := by
    intro p
    funext i
    exact MvPolynomial.aeval_X_left_apply (p i)

/-- The semantic operation on an arbitrary algebra. -/
def run (F : NaturalPolynomialMap R I O) {S : Type u} [CommRing S] [Algebra R S]
    (x : I → S) : O → S := fun i => (F i).run x

/-- Universal coefficient extraction recovers the operation on every test algebra. -/
theorem evaluate_coefficients (F : NaturalPolynomialMap R I O) :
    evaluate (coefficients F) = F := coefficientEquiv.left_inv F

/-- The extracted coordinate polynomial evaluates to the original semantic value
on every test algebra, including zero rings and empty input/output tuples. -/
theorem run_eq_aeval (F : NaturalPolynomialMap R I O)
    {S : Type u} [CommRing S] [Algebra R S] (x : I → S) (i : O) :
    run F x i = MvPolynomial.aeval x (coefficients F i) := by
  exact (congrArg (fun G : NaturalPolynomialMap R I O => run G x i)
    (evaluate_coefficients F)).symm

/-- Changing coefficients is restriction of the test-algebra category. -/
def changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalPolynomialMap R I O) : NaturalPolynomialMap R' I O :=
  fun i => (F i).changeBase f

/-- No flatness hypothesis is used in extracting the extended coefficients. -/
theorem coefficients_changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalPolynomialMap R I O) :
    coefficients (changeBase f F) = fun i => MvPolynomial.map f (coefficients F i) := by
  obtain ⟨p, rfl⟩ := (coefficientEquiv (R := R) (I := I) (O := O)).symm.surjective F
  funext i
  exact congrArg (MvPolynomial.map f) (MvPolynomial.aeval_X_left_apply (p i)).symm

end NaturalPolynomialMap

/-- A family of linear maps on all test algebras with the full naturality condition. -/
@[ext]
structure NaturalLinearMap (R : Type u) [CommRing R] (m n : ℕ) where
  run {S : Type u} [CommRing S] [Algebra R S] : (Fin m → S) →ₗ[S] (Fin n → S)
  natural {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (x : Fin m → S) :
    (fun i => f (run x i)) = run (fun i => f (x i))

namespace NaturalLinearMap

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Read the columns at the standard basis over the coefficient ring. -/
def matrix (F : NaturalLinearMap R m n) : Matrix (Fin n) (Fin m) R :=
  fun i j => F.run (S := R) (Pi.single j 1) i

/-- Extend matrix entries to each test algebra and multiply the input vector. -/
def ofMatrix (M : Matrix (Fin n) (Fin m) R) : NaturalLinearMap R m n where
  run {S} _ _ := Matrix.mulVecLin (M.map (algebraMap R S))
  natural := by
    intro S T _ _ _ _ f x
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul,
      Matrix.map_apply, AlgHom.commutes]

/-- Lemma 8.4, linear part: all natural linear maps are matrices. -/
def matrixEquiv : NaturalLinearMap R m n ≃ Matrix (Fin n) (Fin m) R where
  toFun := matrix
  invFun := ofMatrix
  left_inv := by
    intro F
    apply NaturalLinearMap.ext
    funext S _ _
    apply LinearMap.toMatrix'.injective
    funext i j
    change ((F.matrix.map (algebraMap R S)).mulVec (Pi.single j 1)) i =
      F.run (S := S) (Pi.single j 1) i
    rw [Matrix.mulVec_single_one]
    have hsingle : (fun k => Algebra.ofId R S ((Pi.single j 1 : Fin m → R) k)) =
        (Pi.single j 1 : Fin m → S) := by
      funext k
      by_cases h : k = j <;> simp [Pi.single_apply, h]
    have h := F.natural (Algebra.ofId R S) (Pi.single j 1)
    rw [hsingle] at h
    exact congrFun h i
  right_inv := by
    intro M
    funext i j
    change ((M.map (algebraMap R R)).mulVec (Pi.single j 1)) i = M i j
    exact congrFun (Matrix.mulVec_single_one _ j) i

/-- The extracted matrix computes every input over every coefficient algebra. -/
theorem run_eq_mulVec (F : NaturalLinearMap R m n) {S : Type u}
    [CommRing S] [Algebra R S] (x : Fin m → S) :
    F.run x = (F.matrix.map (algebraMap R S)).mulVec x := by
  exact (congrArg (fun G : NaturalLinearMap R m n => G.run x)
    (matrixEquiv.left_inv F)).symm

/-- A natural linear map is in particular a natural polynomial map. -/
def toPolynomialMap (F : NaturalLinearMap R m n) :
    NaturalPolynomialMap R (Fin m) (Fin n) := fun i =>
  { run {S} _ _ x := F.run (S := S) x i
    natural := fun f x => congrFun (F.natural f x) i }

/-- Extracted coordinate polynomials of a linear map are the linear forms of its matrix. -/
theorem coefficients_toPolynomialMap (F : NaturalLinearMap R m n) (i : Fin n) :
    NaturalPolynomialMap.coefficients F.toPolynomialMap i =
      ∑ j, (MvPolynomial.C (F.matrix i j) : MvPolynomial (Fin m) R) * MvPolynomial.X j := by
  exact congrFun (F.run_eq_mulVec (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)) i

/-- Linear natural maps change coefficients through their actual extracted matrices. -/
def changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalLinearMap R m n) : NaturalLinearMap R' m n :=
  ofMatrix (F.matrix.map f)

/-- Restriction of test algebras agrees with the polynomial operation underlying
coefficient extension of the extracted matrix. -/
theorem toPolynomialMap_changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalLinearMap R m n) :
    (F.changeBase f).toPolynomialMap =
      NaturalPolynomialMap.changeBase f F.toPolynomialMap := by
  apply (NaturalPolynomialMap.coefficientEquiv (R := R')).injective
  change NaturalPolynomialMap.coefficients (F.changeBase f).toPolynomialMap =
    NaturalPolynomialMap.coefficients (NaturalPolynomialMap.changeBase f F.toPolynomialMap)
  rw [NaturalPolynomialMap.coefficients_changeBase]
  funext i
  rw [coefficients_toPolynomialMap, coefficients_toPolynomialMap]
  have hm : (F.changeBase f).matrix = F.matrix.map f := matrixEquiv.right_inv _
  simp only [hm, Matrix.map_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- Matrix extraction commutes with every ring map. -/
theorem matrix_changeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    (F : NaturalLinearMap R m n) : (F.changeBase f).matrix = F.matrix.map f := by
  exact matrixEquiv.right_inv _

end NaturalLinearMap

end SHIGURE.SemanticChanges
