import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PrimitiveLinearResiduals

/-! # All natural linear primitive changes and all coefficient solutions

The coefficient criterion in Theorem 7.8 quantifies over every output and every
monomial of every translated primitive. Its converse reconstructs the original
primitive value graphs and hence the actual Part I model arrows.

## Implementation notes

The forward proof evaluates preservation on the generic polynomial algebra,
which is one of the quantified coefficient algebras. The semantic side remains
the independently supplied all-algebra linear family. Restricting the matrix
correspondence to the two solution sets gives both inverse laws without choosing
a completed model arrow. Shared fixed-sort conditions can restrict this basic
correspondence separately.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial SemanticChanges

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)

/-- Theorem 7.8: all-algebra preservation is exactly zero translated primitive residuals. -/
theorem linearPreservesAll_iff_residual_zero (M : StateMatrices R i.onSort m n) :
    LinearPreservesAll i A B M.toNatural ↔
      (∀ f j, totalLinearResidual i A B M f j = 0) ∧
      (∀ q j, quantityLinearResidual i A B M q j = 0) := by
  constructor
  · intro preserves
    constructor
    · intro f j
      let P := MvPolynomial (InputCoordinate m (T₀.signature.totalArity f).inputs) R
      let xs := universalAssignment (R := R) (m := m) (T₀.signature.totalArity f).inputs
      have same := Term.evaluates_unique (B.evaluate P).obj
        (i.translation.operation (.total f)) _ ((preserves P).total f xs)
        (Term.evaluates_totalValue _ _ _)
      have evaluated := totalLinearResidual_aeval i A B M f P xs j
      dsimp only [P, xs, universalAssignment] at evaluated
      rw [Equiv.apply_symm_apply, aeval_X_left_apply] at evaluated
      exact evaluated.trans (sub_eq_zero.mpr (congrFun same j))
    · intro q j
      let P := MvPolynomial (InputCoordinate m (T₀.signature.quantityArity q).inputs) R
      let xs := universalAssignment (R := R) (m := m) (T₀.signature.quantityArity q).inputs
      have same := Term.evaluates_unique (B.evaluate P).obj
        (i.translation.operation (.quantity q)) _ ((preserves P).quantity q xs)
        (Term.evaluates_totalValue _ _ _)
      have evaluated := quantityLinearResidual_aeval i A B M q P xs j
      dsimp only [P, xs, universalAssignment] at evaluated
      rw [Equiv.apply_symm_apply, aeval_X_left_apply] at evaluated
      exact evaluated.trans (sub_eq_zero.mpr (congrFun same j))
  · rintro ⟨total_zero, quantity_zero⟩ S inst alg
    refine {
      total := ?_
      relation := fun r => isEmptyElim r
      partialDomain := fun p => isEmptyElim p
      partialValue := fun p => isEmptyElim p
      quantity := ?_ }
    · intro f xs
      have same : M.toNatural.app S _ ((A.evaluate S).obj.total f xs) =
          (i.translation.operation (.total f)).totalValue (B.evaluate S).obj
            ((xs.map (M.toNatural.app S)).mapSorts i.onSort) := by
        funext j
        have evaluated := totalLinearResidual_aeval i A B M f S xs j
        rw [total_zero f j, map_zero] at evaluated
        exact sub_eq_zero.mp evaluated.symm
      change (i.translation.operation (.total f)).Evaluates (B.evaluate S).obj
        ((xs.map (M.toNatural.app S)).mapSorts i.onSort)
        (M.toNatural.app S (T₀.signature.totalArity f).output ((A.evaluate S).obj.total f xs))
      rw [same]
      exact Term.evaluates_totalValue _ _ _
    · intro q xs
      have same : M.toNatural.app S _ ((A.evaluate S).obj.quantity q xs) =
          (i.translation.operation (.quantity q)).totalValue (B.evaluate S).obj
            ((xs.map (M.toNatural.app S)).mapSorts i.onSort) := by
        funext j
        have evaluated := quantityLinearResidual_aeval i A B M q S xs j
        rw [quantity_zero q j, map_zero] at evaluated
        exact sub_eq_zero.mp evaluated.symm
      change (i.translation.operation (.quantity q)).Evaluates (B.evaluate S).obj
        ((xs.map (M.toNatural.app S)).mapSorts i.onSort)
        (M.toNatural.app S (T₀.signature.quantityArity q).output ((A.evaluate S).obj.quantity q xs))
      rw [same]
      exact Term.evaluates_totalValue _ _ _

/-- Theorem 7.8: all actual primitive equations are equivalent to all monomial coefficient equations. -/
theorem linearPreservesAll_iff_coeff_zero (M : StateMatrices R i.onSort m n) :
    LinearPreservesAll i A B M.toNatural ↔
      (∀ f j d, coeff d (totalLinearResidual i A B M f j) = 0) ∧
      (∀ q j d, coeff d (quantityLinearResidual i A B M q j) = 0) := by
  rw [linearPreservesAll_iff_residual_zero]
  constructor
  · rintro ⟨ht, hq⟩
    constructor
    · intro f j d
      rw [ht f j, coeff_zero]
    · intro q j d
      rw [hq q j, coeff_zero]
  · rintro ⟨ht, hq⟩
    constructor
    · intro f j
      apply MvPolynomial.ext
      intro d
      exact (ht f j d).trans (coeff_zero d).symm
    · intro q j
      apply MvPolynomial.ext
      intro d
      exact (hq q j d).trans (coeff_zero d).symm

/-- The entire coefficient solution set, before imposing shared fixed-sort conditions. -/
def LinearMatrixChange :=
  {M : StateMatrices R i.onSort m n //
    (∀ f j d, coeff d (totalLinearResidual i A B M f j) = 0) ∧
    (∀ q j d, coeff d (quantityLinearResidual i A B M q j) = 0)}

/-- Theorem 7.8: every coefficient solution and every independent semantic change occur once. -/
def linearChangeMatrixEquiv : LinearMatrixChange i A B ≃ NaturalLinearPrimitiveChange i A B where
  toFun M := ⟨M.val.toNatural, (linearPreservesAll_iff_coeff_zero i A B M.val).2 M.property⟩
  invFun H := ⟨H.val.matrices, (linearPreservesAll_iff_coeff_zero i A B H.val.matrices).1 (by
    rw [NaturalLinearStateFamily.toNatural_matrices]
    exact H.property)⟩
  left_inv M := Subtype.ext (StateMatrices.matrices_toNatural M.val)
  right_inv H := Subtype.ext H.val.toNatural_matrices

/-- Reading the semantic family of the coefficient solution uses the original matrix evaluator. -/
theorem linearChangeMatrixEquiv_val (M : LinearMatrixChange i A B) :
    (linearChangeMatrixEquiv i A B M).val = M.val.toNatural := rfl

/-- Reading the matrix solution uses exactly the original independent family's extracted entries. -/
theorem linearChangeMatrixEquiv_symm_val (H : NaturalLinearPrimitiveChange i A B) :
    ((linearChangeMatrixEquiv i A B).symm H).val = H.val.matrices := rfl

/-- The whole original all-algebra state family is recovered from its coefficient solution. -/
theorem linearChangeMatrixEquiv_symm_toNatural (H : NaturalLinearPrimitiveChange i A B) :
    ((linearChangeMatrixEquiv i A B).symm H).val.toNatural = H.val :=
  H.val.toNatural_matrices

/-- The actual model arrow reconstructed from a coefficient solution keeps every carrier value. -/
theorem linearChangeMatrixEquiv_toModelHom_apply (M : LinearMatrixChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] (s : T₀.signature.SortType)
    (x : Fin (m s) → S) :
    ((linearChangeMatrixEquiv i A B M).toModelHom S).hom.onSort s x =
      M.val.toNatural.app S s x := rfl

variable {i A B}

/-- The original all-algebra equations survive restriction to algebras over any target ring. -/
theorem LinearPreservesAll.semanticBaseChange {R' : Type u} [CommRing R']
    {H : NaturalLinearStateFamily R i.onSort m n} (preserves : LinearPreservesAll i A B H)
    (g : R →+* R') :
    LinearPreservesAll i (A.baseChange g) (B.baseChange g) (H.semanticBaseChange g) := by
  intro S inst alg
  letI : Algebra R S := Algebra.compHom S g
  exact preserves S

/-- Semantic coefficient change is restriction of the independent family and actual equations. -/
def NaturalLinearPrimitiveChange.baseChange {R' : Type u} [CommRing R']
    (H : NaturalLinearPrimitiveChange i A B) (g : R →+* R') :
    NaturalLinearPrimitiveChange i (A.baseChange g) (B.baseChange g) :=
  ⟨H.val.semanticBaseChange g, H.property.semanticBaseChange g⟩

/-- Coefficient change of solutions follows from transport of every residual coefficient. -/
def LinearMatrixChange.baseChange {R' : Type u} [CommRing R']
    (M : LinearMatrixChange i A B) (g : R →+* R') :
    LinearMatrixChange i (A.baseChange g) (B.baseChange g) :=
  ⟨M.val.map g, by
    constructor
    · intro f j d
      rw [totalLinearResidual_coeff_baseChange, M.property.1 f j d, map_zero]
    · intro q j d
      rw [quantityLinearResidual_coeff_baseChange, M.property.2 q j d, map_zero]⟩

/-- The matrix solution's coefficient change reads entrywise transport. -/
theorem LinearMatrixChange.baseChange_val {R' : Type u} [CommRing R']
    (M : LinearMatrixChange i A B) (g : R →+* R') :
    (M.baseChange g).val = M.val.map g := rfl

/-- The semantic change's coefficient transport reads the independent restricted family. -/
theorem NaturalLinearPrimitiveChange.baseChange_val {R' : Type u} [CommRing R']
    (H : NaturalLinearPrimitiveChange i A B) (g : R →+* R') :
    (H.baseChange g).val = H.val.semanticBaseChange g := rfl

/-- The solution correspondence is natural under arbitrary coefficient ring homomorphisms. -/
theorem linearChangeMatrixEquiv_baseChange {R' : Type u} [CommRing R']
    (M : LinearMatrixChange i A B) (g : R →+* R') :
    linearChangeMatrixEquiv i (A.baseChange g) (B.baseChange g) (M.baseChange g) =
      (linearChangeMatrixEquiv i A B M).baseChange g :=
  Subtype.ext (StateMatrices.toNatural_map M.val g)

/-- The inverse correspondence also transports the original extracted matrix entries. -/
theorem linearChangeMatrixEquiv_symm_baseChange {R' : Type u} [CommRing R']
    (H : NaturalLinearPrimitiveChange i A B) (g : R →+* R') :
    ((linearChangeMatrixEquiv i (A.baseChange g) (B.baseChange g)).symm
      (H.baseChange g)) = ((linearChangeMatrixEquiv i A B).symm H).baseChange g :=
  Subtype.ext (H.val.matrices_semanticBaseChange g)

end SHIGURE.PolynomialRealizations
