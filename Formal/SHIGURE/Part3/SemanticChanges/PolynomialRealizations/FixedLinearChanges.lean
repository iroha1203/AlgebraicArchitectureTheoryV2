import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearStateFamilies

/-! # Fixed shared sorts in the natural linear correspondence

The fixed shared-sort condition of Theorem 7.8 uses the same specified rank
identification on the actual carriers and on the matrix rows.

## Implementation notes

The input `ranks` is the identification of the shared finite-free carriers.
Semantic fixedness is identity on every coefficient algebra; matrix fixedness
is the corresponding Kronecker matrix over the base ring. Neither condition
contains an assumed correspondence. The proof reduces each specified rank
identification to equality and uses the independently established matrix
correspondence. Zero ranks and zero coefficient rings are included.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {σ τ : Type u}
  {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}

/-- Shared components act as the transported identity on every actual carrier.
The fixed sorts and rank identifications are the fixed-data input of Theorem 7.8.
-/
def fixesSharedSorts (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (H : NaturalLinearStateFamily R sortMap m n) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (s : σ) (hs : s ∈ fixed)
    (x : Fin (m s) → A) (j : Fin (n (sortMap s))),
    H.app A s x j = x (Fin.cast (ranks s hs) j)

/-- Shared components have the identity entries along the specified rank identification. -/
def fixedMatrices (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (M : StateMatrices R sortMap m n) : Prop :=
  ∀ (s : σ) (hs : s ∈ fixed) (i : Fin (n (sortMap s))) (j : Fin (m s)),
    M s i j = if Fin.cast (ranks s hs) i = j then 1 else 0

/-- The single-component API behind fixed-state matrix extraction. -/
private theorem fixed_component_iff {a b : ℕ} (h : b = a)
    (H : NaturalLinearMap R (ULift.{u} (Fin a)) (ULift.{u} (Fin b))) :
    (∀ (A : Type u) [CommRing A] [Algebra R A] (x : Fin a → A) (j : Fin b),
      H.app A (fun i => x i.down) ⟨j⟩ = x (Fin.cast h j)) ↔
    (∀ (i : Fin b) (j : Fin a),
      extractMatrix H ⟨i⟩ ⟨j⟩ = if Fin.cast h i = j then 1 else 0) := by
  cases h
  let identity : NaturalLinearMap R (ULift.{u} (Fin a)) (ULift.{u} (Fin a)) :=
    { app := fun _ _ _ => LinearMap.id
      naturality := fun _ _ _ => rfl }
  have identity_entries (i j : Fin a) :
      extractMatrix identity ⟨i⟩ ⟨j⟩ = if i = j then 1 else 0 := by
    change (Pi.single (ULift.up j) (1 : R) : ULift.{u} (Fin a) → R) (ULift.up i) = _
    by_cases hij : i = j <;> simp [Pi.single_apply, hij]
  constructor
  · intro same
    have eq_identity : H = identity := by
      apply NaturalLinearMap.ext
      intro A inst alg
      apply LinearMap.ext
      intro x
      funext ⟨j⟩
      exact same A (fun i => x ⟨i⟩) j
    intro i j
    rw [eq_identity]
    exact identity_entries i j
  · intro entries
    have eq_identity : H = identity := by
      apply (matrixEquiv (R := R) (ι := ULift.{u} (Fin a))
        (κ := ULift.{u} (Fin a))).symm.injective
      funext ⟨i⟩ ⟨j⟩
      exact (entries i j).trans (identity_entries i j).symm
    rw [eq_identity]
    intro A inst alg x j
    rfl

/-- Theorem 7.8's fixed shared-sort condition is equivalent on every shared sort. -/
theorem fixesSharedSorts_iff_fixedMatrices (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (H : NaturalLinearStateFamily R sortMap m n) :
    fixesSharedSorts fixed ranks H ↔ fixedMatrices fixed ranks H.matrices := by
  constructor
  · intro same s hs
    exact (fixed_component_iff (ranks s hs) (H s)).1
      (fun A _ _ x j => same A s hs x j)
  · intro entries A inst alg s hs x j
    exact (fixed_component_iff (ranks s hs) (H s)).2 (entries s hs) A x j

/-- Fixed matrices evaluate to exactly the fixed all-algebra semantic families. -/
theorem fixedMatrices_iff_fixesSharedSorts (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (M : StateMatrices R sortMap m n) :
    fixedMatrices fixed ranks M ↔ fixesSharedSorts fixed ranks M.toNatural := by
  rw [fixesSharedSorts_iff_fixedMatrices, StateMatrices.matrices_toNatural]

/-- The unrestricted correspondence restricts to all fixed families on both sides.
No primitive-preservation condition is added at this fixed-component stage.
-/
def fixedStateMatrixEquiv (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s) :
    {M : StateMatrices R sortMap m n // fixedMatrices fixed ranks M} ≃
      {H : NaturalLinearStateFamily R sortMap m n // fixesSharedSorts fixed ranks H} where
  toFun M := ⟨M.val.toNatural, (fixedMatrices_iff_fixesSharedSorts fixed ranks M.val).1
    M.property⟩
  invFun H := ⟨H.val.matrices, (fixesSharedSorts_iff_fixedMatrices fixed ranks H.val).1
    H.property⟩
  left_inv M := Subtype.ext (StateMatrices.matrices_toNatural M.val)
  right_inv H := Subtype.ext (NaturalLinearStateFamily.toNatural_matrices H.val)

/-- Forward fixed correspondence retains the original all-algebra matrix evaluation. -/
@[simp] theorem fixedStateMatrixEquiv_apply_val (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (M : {M : StateMatrices R sortMap m n // fixedMatrices fixed ranks M}) :
    (fixedStateMatrixEquiv fixed ranks M).val = M.val.toNatural := rfl

/-- Inverse fixed correspondence extracts the original base-ring state matrices. -/
@[simp] theorem fixedStateMatrixEquiv_symm_apply_val (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (H : {H : NaturalLinearStateFamily R sortMap m n // fixesSharedSorts fixed ranks H}) :
    ((fixedStateMatrixEquiv fixed ranks).symm H).val = H.val.matrices := rfl

end SHIGURE.PolynomialRealizations
