import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Natural linear maps are matrices over the coefficient ring

The linear clause of Lemma 8.4. Every component is an actual linear map;
naturality under the structure map from `R` determines its matrix over
every `R`-algebra. No flatness or nonzero-ring assumption is used.

## Implementation notes

The semantic family stores linear maps, not matrices or their existence.
The matrix is extracted at `R`, and mathlib's standard basis identifies
its base change with the map on each other algebra.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialNaturalMaps

open MvPolynomial

variable (R : Type u) [CommRing R] (ι κ : Type u)

/-- The semantic linear families in the second clause of Lemma 8.4. -/
structure NaturalLinearMap where
  /-- A linear map on every coefficient algebra, without choosing a matrix. -/
  app (S : Type u) [CommRing S] [Algebra R S] : (ι → S) →ₗ[S] (κ → S)
  /-- Naturality under all algebra homomorphisms. -/
  naturality {S T : Type u} [CommRing S] [CommRing T]
      [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (x : ι → S) (i : κ) :
    f (app S x i) = app T (f ∘ x) i

variable {R ι κ}

/-- Forget linearity while keeping the same natural functions. -/
def NaturalLinearMap.toNaturalMap (F : NaturalLinearMap R ι κ) : NaturalMap R ι κ where
  app S _ _ := F.app S
  naturality := F.naturality

/-- Linear families are determined by their component linear maps. -/
@[ext] theorem NaturalLinearMap.ext {F G : NaturalLinearMap R ι κ}
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S], F.app S = G.app S) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      have e : f = g := by
        funext S inst alg
        exact h S
      cases e
      rfl

variable [Fintype ι] [DecidableEq ι]

/-- A matrix over `R` gives its entrywise base-changed linear maps over all algebras. -/
def evaluateMatrix (M : Matrix κ ι R) : NaturalLinearMap R ι κ where
  app S _ _ := (M.map (algebraMap R S)).mulVecLin
  naturality f x i := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

/-- The matrix is extracted from the linear map on the coefficient ring itself. -/
def extractMatrix (F : NaturalLinearMap R ι κ) : Matrix κ ι R :=
  LinearMap.toMatrix' (F.app R)

/-- Naturality sends the base-ring standard basis values to every algebra. -/
theorem matrix_basis (F : NaturalLinearMap R ι κ)
    (S : Type u) [CommRing S] [Algebra R S] (j : ι) (i : κ) :
    algebraMap R S (extractMatrix F i j) = F.app S (Pi.single j 1) i := by
  have h := F.naturality (Algebra.ofId R S) (Pi.single j 1) i
  have hs : (Algebra.ofId R S) ∘ Pi.single j (1 : R) = Pi.single j (1 : S) := by
    funext k
    by_cases hk : k = j <;> simp [Pi.single_apply, hk]
  rw [hs] at h
  exact h

/-- The extracted matrix recovers the actual linear map on every coefficient algebra. -/
theorem evaluateMatrix_extract_app (F : NaturalLinearMap R ι κ)
    (S : Type u) [CommRing S] [Algebra R S] :
    (evaluateMatrix (extractMatrix F)).app S = F.app S := by
  apply (Pi.basisFun S ι).ext
  intro j
  ext i
  simpa only [evaluateMatrix, Pi.basisFun_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply] using matrix_basis F S j i

/-- Extracting an evaluated matrix recovers its entries over `R`. -/
theorem extractMatrix_evaluateMatrix (M : Matrix κ ι R) :
    extractMatrix (evaluateMatrix M) = M := by
  ext i j
  simp [extractMatrix, evaluateMatrix, LinearMap.toMatrix']

/-- Lemma 8.4's matrix correspondence includes zero input or output ranks. -/
def matrixEquiv : Matrix κ ι R ≃ NaturalLinearMap R ι κ where
  toFun := evaluateMatrix
  invFun := extractMatrix
  left_inv := extractMatrix_evaluateMatrix
  right_inv F := NaturalLinearMap.ext (evaluateMatrix_extract_app F)

/-- The polynomial extracted from a linear family has exactly its matrix's degree-one form.
This connects both correspondences of Lemma 8.4 on the same semantic input. -/
theorem extract_toNaturalMap (F : NaturalLinearMap R ι κ) (i : κ) :
    extract F.toNaturalMap i =
      ∑ j, C (extractMatrix F i j) * X j := by
  have h := evaluateMatrix_extract_app F (MvPolynomial ι R)
  change F.app (MvPolynomial ι R) X i = _
  rw [← h]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
