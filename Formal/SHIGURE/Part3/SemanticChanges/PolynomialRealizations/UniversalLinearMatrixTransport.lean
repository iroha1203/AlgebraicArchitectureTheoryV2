import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrices

/-! # Naturality and algebra points of the universal fixed matrix

The universal matrix of Theorem 7.8 is natural under arbitrary maps of test
algebras. Through the independently constructed matrix correspondence, this is
the semantic coefficient change on entire all-algebra linear families.

## Implementation notes

Algebra points use the free polynomial algebra's `aeval_unique`, so no finite
generation or flatness assumption enters the correspondence. The fixed sorts
and rank identifications are the same input as in `UniversalLinearMatrices`.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {σ τ : Type u} {R : Type u} [CommRing R]
  {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}
  (fixed : Set σ) (ranks : ∀ s ∈ fixed, n (sortMap s) = m s)
  (S : Type u) [CommRing S] [Algebra R S]

/-- Theorem 7.8 coordinate rule. The inverse assignment uses the variable sort and its row and
column to recover an entry outside the prescribed fixed blocks. -/
theorem matrixAssignmentEquiv_symm_apply
    (M : {M : StateMatrices S sortMap m n // fixedMatrices fixed ranks M})
    (v : UniversalMatrixVariable sortMap m n fixed) :
    (matrixAssignmentEquiv (R := R) fixed ranks S).symm M v =
      M.val v.1.val v.2.1 v.2.2 := rfl

/-- The inverse universal family correspondence reads the independently extracted entries. -/
theorem universalFixedFamilyEquiv_symm_apply
    (H : {H : NaturalLinearStateFamily S sortMap m n // fixesSharedSorts fixed ranks H})
    (v : UniversalMatrixVariable sortMap m n fixed) :
    (universalFixedFamilyEquiv (R := R) fixed ranks S).symm H v =
      H.val.matrices v.1.val v.2.1 v.2.2 := rfl

variable {S} {S' : Type u} [CommRing S'] [Algebra R S']

/-- The universal fixed matrix commutes entrywise with every map of test algebras. -/
theorem universalMatrixEvaluation_naturality (g : S →ₐ[R] S')
    (x : UniversalMatrixVariable sortMap m n fixed → S) :
    universalMatrixEvaluation (R := R) fixed ranks S' (fun v => g (x v)) =
      (universalMatrixEvaluation (R := R) fixed ranks S x).map g.toRingHom := by
  classical
  funext s i j
  rw [StateMatrices.map_apply]
  by_cases hs : s ∈ fixed
  · rw [universalMatrixEvaluation_mem (R := R) fixed ranks S' _ s hs,
      universalMatrixEvaluation_mem (R := R) fixed ranks S _ s hs]
    split_ifs <;> simp only [map_one, map_zero]
  · rw [universalMatrixEvaluation_not_mem (R := R) fixed ranks S' _ s hs,
      universalMatrixEvaluation_not_mem (R := R) fixed ranks S _ s hs]
    rfl

/-- Naturality is semantic scalar restriction on the complete all-algebra family. -/
theorem universalFixedFamilyEquiv_naturality (g : S →ₐ[R] S')
    (x : UniversalMatrixVariable sortMap m n fixed → S) :
    (universalFixedFamilyEquiv (R := R) fixed ranks S' (fun v => g (x v))).val =
      (universalFixedFamilyEquiv (R := R) fixed ranks S x).val.semanticBaseChange
        g.toRingHom := by
  rw [universalFixedFamilyEquiv_val, universalFixedFamilyEquiv_val,
    universalMatrixEvaluation_naturality fixed ranks g x, StateMatrices.toNatural_map]

variable (S)

/-- Algebra points of the free entry ring are precisely assignments of its variable entries. -/
def universalAssignmentEquiv :
    (UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) ≃
      (UniversalMatrixVariable sortMap m n fixed → S) where
  toFun φ v := φ (X v)
  invFun x := aeval x
  left_inv φ := (aeval_unique φ).symm
  right_inv x := by
    funext v
    exact aeval_X x v

/-- The algebra-point parametrization of every fixed state matrix over a test algebra. -/
def universalMatrixPointEquiv :
    (UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) ≃
      {M : StateMatrices S sortMap m n // fixedMatrices fixed ranks M} :=
  (universalAssignmentEquiv (R := R) (sortMap := sortMap) (m := m) (n := n)
    fixed S).trans (matrixAssignmentEquiv (R := R) fixed ranks S)

/-- Algebra points recover every fixed independent natural linear family on all test algebras. -/
def universalFixedFamilyPointEquiv :
    (UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) ≃
      {H : NaturalLinearStateFamily S sortMap m n // fixesSharedSorts fixed ranks H} :=
  (universalAssignmentEquiv (R := R) (sortMap := sortMap) (m := m) (n := n)
    fixed S).trans (universalFixedFamilyEquiv (R := R) fixed ranks S)

/-- An algebra point evaluates the original universal matrix through its own ring map. -/
theorem universalMatrixPointEquiv_val
    (φ : UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) :
    (universalMatrixPointEquiv (R := R) fixed ranks S φ).val =
      (universalStateMatrix (R := R) fixed ranks).map φ.toRingHom := by
  change (universalStateMatrix (R := R) fixed ranks).map
    (aeval (fun v => φ (X v))).toRingHom = _
  have same : aeval (fun v => φ (X v)) = φ := (aeval_unique φ).symm
  rw [same]

/-- The algebra point's entire semantic family evaluates its transported universal matrix. -/
theorem universalFixedFamilyPointEquiv_val
    (φ : UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) :
    (universalFixedFamilyPointEquiv (R := R) fixed ranks S φ).val =
      ((universalStateMatrix (R := R) fixed ranks).map φ.toRingHom).toNatural := by
  change (universalMatrixPointEquiv (R := R) fixed ranks S φ).val.toNatural = _
  rw [universalMatrixPointEquiv_val]

variable {S}

/-- Postcomposition of algebra points is entrywise coefficient transport of fixed matrices. -/
theorem universalMatrixPointEquiv_naturality (g : S →ₐ[R] S')
    (φ : UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) :
    (universalMatrixPointEquiv (R := R) fixed ranks S' (g.comp φ)).val =
      (universalMatrixPointEquiv (R := R) fixed ranks S φ).val.map g.toRingHom := by
  change universalMatrixEvaluation (R := R) fixed ranks S' (fun v => g (φ (X v))) =
      (universalMatrixEvaluation (R := R) fixed ranks S (fun v => φ (X v))).map g.toRingHom
  exact universalMatrixEvaluation_naturality (R := R) fixed ranks g _

/-- Postcomposing an algebra point transports its full semantic family by coefficient change. -/
theorem universalFixedFamilyPointEquiv_naturality (g : S →ₐ[R] S')
    (φ : UniversalMatrixRing R sortMap m n fixed →ₐ[R] S) :
    (universalFixedFamilyPointEquiv (R := R) fixed ranks S' (g.comp φ)).val =
      (universalFixedFamilyPointEquiv (R := R) fixed ranks S φ).val.semanticBaseChange
        g.toRingHom := by
  change (universalFixedFamilyEquiv (R := R) fixed ranks S'
    (fun v => g (φ (X v)))).val =
      (universalFixedFamilyEquiv (R := R) fixed ranks S
        (fun v => φ (X v))).val.semanticBaseChange g.toRingHom
  exact universalFixedFamilyEquiv_naturality (R := R) fixed ranks g _

variable (S)

/-- Reading a variable at the inverse algebra point recovers its fixed matrix entry. -/
theorem universalMatrixPointEquiv_symm_X
    (M : {M : StateMatrices S sortMap m n // fixedMatrices fixed ranks M})
    (v : UniversalMatrixVariable sortMap m n fixed) :
    (universalMatrixPointEquiv (R := R) fixed ranks S).symm M (X v) =
      M.val v.1.val v.2.1 v.2.2 := by
  exact aeval_X _ v

/-- The inverse algebra point reads every independent family's original extracted entry. -/
theorem universalFixedFamilyPointEquiv_symm_X
    (H : {H : NaturalLinearStateFamily S sortMap m n // fixesSharedSorts fixed ranks H})
    (v : UniversalMatrixVariable sortMap m n fixed) :
    (universalFixedFamilyPointEquiv (R := R) fixed ranks S).symm H (X v) =
      H.val.matrices v.1.val v.2.1 v.2.2 := by
  exact aeval_X _ v

end SHIGURE.PolynomialRealizations
