import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges

/-! # Composition and identity of all-sort natural linear state families

The linear correspondence in Theorem 7.8 retains identity and composition of
the original state maps at every coefficient algebra. The matrix at a composite
sort map is the target component at the translated middle sort times the source
component.

## Implementation notes

Composition is defined on the independently supplied linear maps, before matrix
extraction. `LinearMap.toMatrix'_comp` computes the lifted matrix, and mathlib's
`Matrix.submatrix_mul_equiv` transfers the middle index along `Equiv.ulift`.
The actual primitive equations compose by the existing Part I horizontal map
construction, including its pullback comparison.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {σ τ υ ω : Type u}
  {f : σ → τ} {g : τ → υ} {h : υ → ω}
  {m : σ → ℕ} {n : τ → ℕ} {p : υ → ℕ} {q : ω → ℕ}

/-- Compose the independent all-algebra linear maps at the translated middle sort. -/
def NaturalLinearStateFamily.comp (K : NaturalLinearStateFamily R g n p)
    (H : NaturalLinearStateFamily R f m n) : NaturalLinearStateFamily R (g ∘ f) m p :=
  fun s => {
    app := fun S _ _ => ((K (f s)).app S).comp ((H s).app S)
    naturality := fun φ x j => by
      change φ ((K (f s)).app _ ((H s).app _ x) j) =
        (K (f s)).app _ ((H s).app _ (φ ∘ x)) j
      rw [(K (f s)).naturality]
      exact congrArg (fun v => (K (f s)).app _ v j)
        (funext fun k => (H s).naturality φ x k) }

/-- The actual unlifted carrier reads exactly ordinary function composition. -/
theorem NaturalLinearStateFamily.comp_app (K : NaturalLinearStateFamily R g n p)
    (H : NaturalLinearStateFamily R f m n) (S : Type u) [CommRing S] [Algebra R S]
    (s : σ) (x : Fin (m s) → S) :
    (K.comp H).app S s x = K.app S (f s) (H.app S s x) := rfl

/-- Identity of state matrices is the identity matrix at every sort. -/
def StateMatrices.identity (R : Type u) [CommRing R] {σ : Type u} (m : σ → ℕ) :
    StateMatrices R id m m := fun s => show Matrix (Fin (m s)) (Fin (m s)) R from 1

/-- Matrix composition uses the component at the translated middle sort. -/
def StateMatrices.comp (N : StateMatrices R g n p) (M : StateMatrices R f m n) :
    StateMatrices R (g ∘ f) m p := fun s => N (f s) * M s

/-- The independent identity family's extracted matrix is the full identity matrix. -/
theorem identityLinearStateFamily_matrices :
    (identityLinearStateFamily R m).matrices = StateMatrices.identity R m := by
  funext s
  change (LinearMap.toMatrix' (LinearMap.id :
    (ULift.{u} (Fin (m s)) → R) →ₗ[R] (ULift.{u} (Fin (m s)) → R))).submatrix
      ULift.up ULift.up = 1
  rw [LinearMap.toMatrix'_id]
  exact Matrix.submatrix_one_equiv (Equiv.ulift.symm)

/-- Matrix extraction preserves composition, including empty intermediate finite rank. -/
theorem NaturalLinearStateFamily.matrices_comp (K : NaturalLinearStateFamily R g n p)
    (H : NaturalLinearStateFamily R f m n) :
    (K.comp H).matrices = K.matrices.comp H.matrices := by
  funext s
  change (LinearMap.toMatrix' (((K (f s)).app R).comp ((H s).app R))).submatrix
    ULift.up ULift.up = _
  rw [LinearMap.toMatrix'_comp]
  exact (Matrix.submatrix_mul_equiv _ _ ULift.up Equiv.ulift.symm ULift.up).symm

/-- Extending identity matrices recovers the original identity on every coefficient algebra. -/
theorem StateMatrices.toNatural_identity :
    (StateMatrices.identity R m).toNatural = identityLinearStateFamily R m := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [StateMatrices.matrices_toNatural, identityLinearStateFamily_matrices]

/-- Extending the matrix product recovers composition of the independent natural families. -/
theorem StateMatrices.toNatural_comp (N : StateMatrices R g n p)
    (M : StateMatrices R f m n) :
    (N.comp M).toNatural = N.toNatural.comp M.toNatural := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [StateMatrices.matrices_toNatural, NaturalLinearStateFamily.matrices_comp,
    StateMatrices.matrices_toNatural, StateMatrices.matrices_toNatural]

/-- A matrix composite evaluates as the two original matrix maps on every algebra. -/
theorem StateMatrices.comp_app (N : StateMatrices R g n p) (M : StateMatrices R f m n)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    (N.comp M).toNatural.app S s x =
      N.toNatural.app S (f s) (M.toNatural.app S s x) := by
  rw [StateMatrices.toNatural_comp, NaturalLinearStateFamily.comp_app]

/-- The typed right unit keeps the original independent family. -/
theorem NaturalLinearStateFamily.comp_identity (H : NaturalLinearStateFamily R f m n) :
    H.comp (identityLinearStateFamily R m) = H := by
  apply NaturalLinearStateFamily.ext
  intro S inst alg s x
  rfl

/-- The typed left unit uses the identity at every translated target sort. -/
theorem NaturalLinearStateFamily.identity_comp (H : NaturalLinearStateFamily R f m n) :
    (identityLinearStateFamily R n).comp H = H := by
  apply NaturalLinearStateFamily.ext
  intro S inst alg s x
  rfl

/-- The two typed composites agree as whole all-algebra families. -/
theorem NaturalLinearStateFamily.comp_assoc (L : NaturalLinearStateFamily R h p q)
    (K : NaturalLinearStateFamily R g n p) (H : NaturalLinearStateFamily R f m n) :
    (L.comp K).comp H = L.comp (K.comp H) := by
  apply NaturalLinearStateFamily.ext
  intro S inst alg s x
  rfl

/-- Right identity for the extracted all-sort matrix maps. -/
theorem StateMatrices.comp_identity (M : StateMatrices R f m n) :
    M.comp (StateMatrices.identity R m) = M := by
  funext s
  change M s * (1 : Matrix (Fin (m s)) (Fin (m s)) R) = M s
  exact Matrix.mul_one _

/-- Left identity for the extracted all-sort matrix maps. -/
theorem StateMatrices.identity_comp (M : StateMatrices R f m n) :
    (StateMatrices.identity R n).comp M = M := by
  funext s
  change (1 : Matrix (Fin (n (f s))) (Fin (n (f s))) R) * M s = M s
  exact Matrix.one_mul _

/-- Matrix associativity agrees with the translated middle-sort indexing. -/
theorem StateMatrices.comp_assoc (P : StateMatrices R h p q) (N : StateMatrices R g n p)
    (M : StateMatrices R f m n) : (P.comp N).comp M = P.comp (N.comp M) := by
  funext s
  exact Matrix.mul_assoc _ _ _

variable {T₀ T₁ T₂ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  [IsEmpty T₂.signature.Rel] [IsEmpty T₂.signature.Partial]
  {i : Interpretation T₀ T₁} {j : Interpretation T₁ T₂}
  {a : T₀.signature.SortType → ℕ} {b : T₁.signature.SortType → ℕ}
  {c : T₂.signature.SortType → ℕ}
  {A : NaturalModel R T₀ a} {B : NaturalModel R T₁ b} {C : NaturalModel R T₂ c}

/-- Actual translated primitive equations compose on every coefficient algebra. -/
theorem LinearPreservesAll.comp
    {K : NaturalLinearStateFamily R j.onSort b c} (presK : LinearPreservesAll j B C K)
    {H : NaturalLinearStateFamily R i.onSort a b} (presH : LinearPreservesAll i A B H) :
    LinearPreservesAll (j.comp i) A C (K.comp H) := by
  intro S inst alg
  exact (primitiveHorizontal
    (⟨H.app S, presH S⟩ : PrimitiveModelMap i (A.evaluate S) (B.evaluate S))
    (⟨K.app S, presK S⟩ : PrimitiveModelMap j (B.evaluate S) (C.evaluate S))).property

/-- Horizontal composition of independent linear semantic changes. -/
def NaturalLinearPrimitiveChange.comp (K : NaturalLinearPrimitiveChange j B C)
    (H : NaturalLinearPrimitiveChange i A B) : NaturalLinearPrimitiveChange (j.comp i) A C :=
  ⟨K.val.comp H.val, K.property.comp H.property⟩

/-- The reconstructed composite model arrow reads the original two carrier maps in order. -/
theorem NaturalLinearPrimitiveChange.comp_toModelHom_apply
    (K : NaturalLinearPrimitiveChange j B C) (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] (s : T₀.signature.SortType)
    (x : Fin (a s) → S) :
    ((K.comp H).toModelHom S).hom.onSort s x =
      (K.toModelHom S).hom.onSort (i.onSort s) ((H.toModelHom S).hom.onSort s x) := rfl

/-- The actual model composite agrees with horizontal composition including its pullback comparison. -/
theorem NaturalLinearPrimitiveChange.comp_toModelHom
    (K : NaturalLinearPrimitiveChange j B C) (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    (K.comp H).toModelHom S =
      primitiveHorizontalModelHom
        (⟨H.val.app S, H.property S⟩ : PrimitiveModelMap i (A.evaluate S) (B.evaluate S))
        (⟨K.val.app S, K.property S⟩ : PrimitiveModelMap j (B.evaluate S) (C.evaluate S)) := by
  apply Model.hom_ext
  intro s x
  exact (primitiveHorizontalModelHom_apply
    (⟨H.val.app S, H.property S⟩ : PrimitiveModelMap i (A.evaluate S) (B.evaluate S))
    (⟨K.val.app S, K.property S⟩ : PrimitiveModelMap j (B.evaluate S) (C.evaluate S)) s x).symm

end SHIGURE.PolynomialRealizations
