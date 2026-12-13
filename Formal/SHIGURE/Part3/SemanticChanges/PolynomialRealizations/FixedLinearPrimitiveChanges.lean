import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearMatrixChanges

/-! # Fixed shared carriers and actual primitive changes

The shared parameter and value components are fixed in addition to the original
all-algebra primitive equations. Entrywise coefficient transport preserves this
identity condition.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ τ : Type u}
  {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}

/-- Arbitrary coefficient maps preserve identity entries on the specified shared sorts. -/
theorem fixedMatrices_map (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (M : StateMatrices R sortMap m n) (f : R →+* R')
    (same : fixedMatrices fixed ranks M) : fixedMatrices fixed ranks (M.map f) := by
  intro s hs i j
  rw [StateMatrices.map_apply, same s hs i j]
  split_ifs <;> simp only [map_one, map_zero]

/-- Semantic coefficient change fixes the same shared carrier components on all algebras. -/
theorem fixesSharedSorts_semanticBaseChange (fixed : Set σ)
    (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
    (H : NaturalLinearStateFamily R sortMap m n) (f : R →+* R')
    (same : fixesSharedSorts fixed ranks H) :
    fixesSharedSorts fixed ranks (H.semanticBaseChange f) := by
  apply (fixesSharedSorts_iff_fixedMatrices fixed ranks _).2
  rw [NaturalLinearStateFamily.matrices_semanticBaseChange]
  exact fixedMatrices_map fixed ranks H.matrices f
    ((fixesSharedSorts_iff_fixedMatrices fixed ranks H).1 same)

section Changes

variable {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m₀ : T₀.signature.SortType → ℕ} {n₁ : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m₀) (B : NaturalModel R T₁ n₁)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n₁ (i.onSort s) = m₀ s)

/-- All residual-coefficient solutions whose shared components are the specified identities. -/
abbrev FixedLinearMatrixChange :=
  {M : LinearMatrixChange i A B // fixedMatrices fixed ranks M.val}

/-- Independent actual all-algebra changes that also fix the shared carriers. -/
abbrev FixedNaturalLinearChange :=
  {H : NaturalLinearPrimitiveChange i A B // fixesSharedSorts fixed ranks H.val}

/-- Theorem 7.8's coefficient correspondence, with all shared fixed-data conditions retained. -/
def fixedLinearChangeMatrixEquiv :
    FixedLinearMatrixChange i A B fixed ranks ≃ FixedNaturalLinearChange i A B fixed ranks where
  toFun M := ⟨linearChangeMatrixEquiv i A B M.val,
    (fixedMatrices_iff_fixesSharedSorts fixed ranks M.val.val).1 M.property⟩
  invFun H := ⟨(linearChangeMatrixEquiv i A B).symm H.val,
    (fixesSharedSorts_iff_fixedMatrices fixed ranks H.val.val).1 H.property⟩
  left_inv M := Subtype.ext ((linearChangeMatrixEquiv i A B).left_inv M.val)
  right_inv H := Subtype.ext ((linearChangeMatrixEquiv i A B).right_inv H.val)

/-- The complete fixed correspondence retains every original model-arrow carrier value. -/
theorem fixedLinearChangeMatrixEquiv_toModelHom_apply
    (M : FixedLinearMatrixChange i A B fixed ranks)
    (S : Type u) [CommRing S] [Algebra R S] (s : T₀.signature.SortType)
    (x : Fin (m₀ s) → S) :
    (((fixedLinearChangeMatrixEquiv i A B fixed ranks M).val).toModelHom S).hom.onSort s x =
      M.val.val.toNatural.app S s x := rfl

/-- The recovered model arrows are natural under the original coefficient-algebra maps. -/
theorem NaturalLinearPrimitiveChange.toModelHom_naturality
    (H : NaturalLinearPrimitiveChange i A B) {S S' : Type u}
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S'] (f : S →ₐ[R] S') :
    NaturalModel.map A f ≫ H.toModelHom S' =
      H.toModelHom S ≫ i.pullback.map (NaturalModel.map B f) := by
  apply Model.hom_ext
  intro s x
  change H.val.app S' s (fun j => f (x j)) = fun j => f (H.val.app S s x j)
  funext j
  exact (H.val.app_naturality f s x j).symm

variable {i A B fixed ranks}

/-- Coefficient change transports all residual solutions and preserves the fixed identities. -/
def FixedLinearMatrixChange.baseChange
    (M : FixedLinearMatrixChange i A B fixed ranks) (f : R →+* R') :
    FixedLinearMatrixChange i (A.baseChange f) (B.baseChange f) fixed ranks :=
  ⟨M.val.baseChange f, fixedMatrices_map fixed ranks M.val.val f M.property⟩

/-- Independent semantic coefficient transport preserves both primitive and fixed conditions. -/
def FixedNaturalLinearChange.baseChange
    (H : FixedNaturalLinearChange i A B fixed ranks) (f : R →+* R') :
    FixedNaturalLinearChange i (A.baseChange f) (B.baseChange f) fixed ranks :=
  ⟨H.val.baseChange f,
    fixesSharedSorts_semanticBaseChange fixed ranks H.val.val f H.property⟩

/-- The full fixed correspondence is natural for every coefficient-ring homomorphism. -/
theorem fixedLinearChangeMatrixEquiv_baseChange
    (M : FixedLinearMatrixChange i A B fixed ranks) (f : R →+* R') :
    fixedLinearChangeMatrixEquiv i (A.baseChange f) (B.baseChange f) fixed ranks
        (M.baseChange f) =
      (fixedLinearChangeMatrixEquiv i A B fixed ranks M).baseChange f :=
  Subtype.ext (linearChangeMatrixEquiv_baseChange M.val f)

end Changes

end SHIGURE.PolynomialRealizations
