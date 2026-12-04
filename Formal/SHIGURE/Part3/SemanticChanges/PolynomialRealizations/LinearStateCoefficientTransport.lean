import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearStateFamilies

/-! # Coefficient transport of independent natural linear state families

The linear part of Lemma 8.4 is compatible with arbitrary coefficient ring maps.

## Implementation notes

Semantic transport uses the original linear maps with `Algebra.compHom`, before
extracting any matrices. The coefficient comparison follows by evaluating their
standard basis vectors. In particular, the construction includes zero ranks and
zero rings, and requires no flatness hypothesis.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {σ τ : Type u} {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}

/-- Restrict the original linear maps to algebras over the target coefficient ring. -/
def restrictNaturalLinearMap {ι κ : Type u} (f : R →+* S)
    (H : NaturalLinearMap R ι κ) : NaturalLinearMap S ι κ where
  app A _ _ := by
    letI : Algebra R A := Algebra.compHom A f
    exact H.app A
  naturality {A B} _ _ _ _ g x i := by
    letI : Algebra R A := Algebra.compHom A f
    letI : Algebra R B := Algebra.compHom B f
    let gR : A →ₐ[R] B :=
      { g.toRingHom with
        commutes' := fun r => by
          change g (algebraMap S A (f r)) = algebraMap S B (f r)
          exact g.commutes (f r) }
    exact H.naturality gR x i

/-- Matrix extraction commutes with scalar restriction of the independent maps. -/
theorem extractMatrix_restrictNaturalLinearMap {ι κ : Type u}
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (H : NaturalLinearMap R ι κ) :
    extractMatrix (restrictNaturalLinearMap f H) = (extractMatrix H).map f := by
  letI : Algebra R S := Algebra.compHom S f
  ext i j
  change H.app S (Pi.single j 1) i = f (extractMatrix H i j)
  exact (matrix_basis H S j i).symm

/-- Entrywise coefficient transport on every state matrix. -/
def StateMatrices.map (M : StateMatrices R sortMap m n) (f : R →+* S) :
    StateMatrices S sortMap m n := fun s => (M s).map f

/-- Read an entry of the transported matrix without expanding its construction. -/
@[simp] theorem StateMatrices.map_apply (M : StateMatrices R sortMap m n)
    (f : R →+* S) (s : σ) (i : Fin (n (sortMap s))) (j : Fin (m s)) :
    M.map f s i j = f (M s i j) := rfl

/-- The identity coefficient map fixes every matrix entry. -/
@[simp] theorem StateMatrices.map_id (M : StateMatrices R sortMap m n) :
    M.map (RingHom.id R) = M := rfl

/-- Two entrywise transports agree with the composite ring homomorphism. -/
theorem StateMatrices.map_comp (M : StateMatrices R sortMap m n)
    (f : R →+* S) (g : S →+* T) : (M.map f).map g = M.map (g.comp f) := rfl

/-- Base change is defined on the original all-algebra semantic family. -/
def NaturalLinearStateFamily.semanticBaseChange
    (H : NaturalLinearStateFamily R sortMap m n) (f : R →+* S) :
    NaturalLinearStateFamily S sortMap m n := fun s => restrictNaturalLinearMap f (H s)

/-- The actual carrier evaluator reads the original family on the restricted algebra. -/
theorem NaturalLinearStateFamily.app_semanticBaseChange
    (H : NaturalLinearStateFamily R sortMap m n) (f : R →+* S)
    (A : Type u) [CommRing A] [Algebra S A] (s : σ) (x : Fin (m s) → A) :
    letI : Algebra R A := Algebra.compHom A f
    (H.semanticBaseChange f).app A s x = H.app A s x := rfl

/-- Every extracted entry is the ring-map image of its original coefficient. -/
theorem NaturalLinearStateFamily.matrices_semanticBaseChange
    (H : NaturalLinearStateFamily R sortMap m n) (f : R →+* S) :
    (H.semanticBaseChange f).matrices = H.matrices.map f := by
  funext s i j
  exact congrFun (congrFun (extractMatrix_restrictNaturalLinearMap f (H s)) ⟨i⟩) ⟨j⟩

/-- The extracted matrices determine the complete all-algebra family. -/
theorem NaturalLinearStateFamily.matrices_injective :
    Function.Injective (NaturalLinearStateFamily.matrices
      (R := R) (sortMap := sortMap) (m := m) (n := n)) := by
  intro H K h
  calc
    H = H.matrices.toNatural := H.toNatural_matrices.symm
    _ = K.matrices.toNatural := congrArg StateMatrices.toNatural h
    _ = K := K.toNatural_matrices

/-- Entrywise matrix transport represents the independently transported family. -/
theorem StateMatrices.toNatural_map (M : StateMatrices R sortMap m n) (f : R →+* S) :
    (M.map f).toNatural = M.toNatural.semanticBaseChange f := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [StateMatrices.matrices_toNatural, NaturalLinearStateFamily.matrices_semanticBaseChange,
    StateMatrices.matrices_toNatural]

/-- Identity scalar restriction fixes the independent semantic family. -/
@[simp] theorem NaturalLinearStateFamily.semanticBaseChange_id
    (H : NaturalLinearStateFamily R sortMap m n) :
    H.semanticBaseChange (RingHom.id R) = H := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [NaturalLinearStateFamily.matrices_semanticBaseChange, StateMatrices.map_id]

/-- Two semantic scalar restrictions agree with restriction along the composite. -/
theorem NaturalLinearStateFamily.semanticBaseChange_comp
    (H : NaturalLinearStateFamily R sortMap m n) (f : R →+* S) (g : S →+* T) :
    (H.semanticBaseChange f).semanticBaseChange g = H.semanticBaseChange (g.comp f) := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [NaturalLinearStateFamily.matrices_semanticBaseChange,
    NaturalLinearStateFamily.matrices_semanticBaseChange,
    NaturalLinearStateFamily.matrices_semanticBaseChange, StateMatrices.map_comp]

end SHIGURE.PolynomialRealizations
