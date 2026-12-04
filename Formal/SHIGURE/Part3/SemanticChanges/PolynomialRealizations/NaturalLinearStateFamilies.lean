import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-! # Independent natural linear state families and all coordinate matrices

Every component is supplied on all coefficient algebras before extracting its
matrix. The lifted indices keep the coefficient universe independent of the
finite rank, while the public evaluator uses the original finite-free carriers.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {σ τ : Type u}
  {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}

/-- Matrices at all source sorts, with the target rank at the translated sort. -/
abbrev StateMatrices (R : Type u) (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ) :=
  ∀ s, Matrix (Fin (n (sortMap s))) (Fin (m s)) R

/-- Independent natural linear maps, one at every source sort. -/
abbrev NaturalLinearStateFamily (R : Type u) [CommRing R]
    (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ) :=
  ∀ s, NaturalLinearMap R (ULift.{u} (Fin (m s))) (ULift.{u} (Fin (n (sortMap s))))

/-- Evaluate on the original, unlifted finite-free carrier. -/
def NaturalLinearStateFamily.app (H : NaturalLinearStateFamily R sortMap m n)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    Fin (n (sortMap s)) → S :=
  fun j => (H s).app S (fun i => x i.down) ⟨j⟩

/-- The carrier evaluator is linear in sums, at every coefficient algebra. -/
theorem NaturalLinearStateFamily.app_add (H : NaturalLinearStateFamily R sortMap m n)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x y : Fin (m s) → S) :
    H.app S s (x + y) = H.app S s x + H.app S s y := by
  funext j
  exact congrFun ((H s).app S |>.map_add (fun i => x i.down) (fun i => y i.down)) ⟨j⟩

/-- Scalar linearity is over each coefficient algebra itself. -/
theorem NaturalLinearStateFamily.app_smul (H : NaturalLinearStateFamily R sortMap m n)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (a : S) (x : Fin (m s) → S) :
    H.app S s (a • x) = a • H.app S s x := by
  funext j
  exact congrFun ((H s).app S |>.map_smul a (fun i => x i.down)) ⟨j⟩

/-- The actual carrier functions are natural under every coefficient-algebra map. -/
theorem NaturalLinearStateFamily.app_naturality
    (H : NaturalLinearStateFamily R sortMap m n) {S T : Type u}
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (s : σ) (x : Fin (m s) → S) (j : Fin (n (sortMap s))) :
    f (H.app S s x j) = H.app T s (f ∘ x) j :=
  (H s).naturality f (fun i => x i.down) ⟨j⟩

/-- A state family is determined by its values on the original carriers. -/
@[ext] theorem NaturalLinearStateFamily.ext
    {H K : NaturalLinearStateFamily R sortMap m n}
    (same : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S),
      H.app S s x = K.app S s x) : H = K := by
  funext s
  apply NaturalLinearMap.ext
  intro S inst alg
  apply LinearMap.ext
  intro x
  funext ⟨j⟩
  exact congrFun (same S s (fun i => x ⟨i⟩)) j

/-- Evaluate every matrix on all algebras by extending its entries. -/
def StateMatrices.toNatural (M : StateMatrices R sortMap m n) :
    NaturalLinearStateFamily R sortMap m n :=
  fun s => evaluateMatrix (fun i j => M s i.down j.down)

/-- Extract every state matrix from the independently supplied base-ring linear maps. -/
def NaturalLinearStateFamily.matrices (H : NaturalLinearStateFamily R sortMap m n) :
    StateMatrices R sortMap m n :=
  fun s i j => extractMatrix (H s) ⟨i⟩ ⟨j⟩

/-- Extraction after extending all matrix entries recovers every original matrix. -/
@[simp] theorem StateMatrices.matrices_toNatural (M : StateMatrices R sortMap m n) :
    M.toNatural.matrices = M := by
  funext s i j
  exact congrFun (congrFun (extractMatrix_evaluateMatrix
    (fun a b : ULift.{u} (Fin _) => M s a.down b.down)) ⟨i⟩) ⟨j⟩

/-- Matrix evaluation recovers the whole natural linear family on all algebras. -/
@[simp] theorem NaturalLinearStateFamily.toNatural_matrices
    (H : NaturalLinearStateFamily R sortMap m n) : H.matrices.toNatural = H := by
  funext s
  exact (matrixEquiv (R := R) (ι := ULift.{u} (Fin (m s)))
    (κ := ULift.{u} (Fin (n (sortMap s))))).right_inv (H s)

/-- The all-sort version of the linear clause of Lemma 8.4. -/
def stateMatrixEquiv : StateMatrices R sortMap m n ≃ NaturalLinearStateFamily R sortMap m n where
  toFun := StateMatrices.toNatural
  invFun := NaturalLinearStateFamily.matrices
  left_inv := StateMatrices.matrices_toNatural
  right_inv := NaturalLinearStateFamily.toNatural_matrices

/-- Identity on every coefficient algebra, before extracting matrices. -/
def identityLinearStateFamily (R : Type u) [CommRing R] {σ : Type u} (m : σ → ℕ) :
    NaturalLinearStateFamily R id m m :=
  fun _ => { app := fun _ _ _ => LinearMap.id
             naturality := fun _ _ _ => rfl }

/-- The independent identity family acts as identity on each actual carrier. -/
@[simp] theorem identityLinearStateFamily_apply (R : Type u) [CommRing R]
    {σ : Type u} (m : σ → ℕ) (S : Type u) [CommRing S] [Algebra R S]
    (s : σ) (x : Fin (m s) → S) : (identityLinearStateFamily R m).app S s x = x := rfl

end SHIGURE.PolynomialRealizations
