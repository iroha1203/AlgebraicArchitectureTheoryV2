import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearPreservation

/-! # Actual primitive preservation and independent structure residuals

Before imposing either endpoint Law, every translated primitive equation holds
at every coefficient algebra exactly when every output residual is zero.
The forward proof uses the generic polynomial algebra and the original Part I
value graph. The reverse proof evaluates residuals at arbitrary inputs and
reconstructs that same graph through `Term.evaluates_totalValue`.

All monomial coefficients, total and quantity outputs are retained. These
statements require no finite primitive symbol types, no nonzero coefficient
ring, and no positive-rank hypothesis. The target is always the actual given
interpretation's translated term, evaluated in the independent target structure.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial SemanticChanges

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁)
  (A : NaturalStructure R T₀.signature m) (B : NaturalStructure R T₁.signature n)

/-- Evaluation is exactly the difference in the original translated total-operation equation. -/
theorem totalStructureLinearResidual_aeval (M : StateMatrices R i.onSort m n)
    (f : T₀.signature.Total) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.totalArity f).inputs)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs) (totalStructureLinearResidual i A B M f j) =
      M.toNatural.app S _ ((A.toStructure S).total f xs) j -
        (i.translation.operation (.total f)).totalValue (B.toStructure S)
          ((xs.map (M.toNatural.app S)).mapSorts i.onSort) j := by
  rw [totalStructureLinearResidual, map_sub, NaturalLinearStateFamily.app_naturality,
    M.translatedTerm_aeval i B _ S xs j]
  congr 2
  funext k
  exact (A.toStructure_total_aeval S f xs k).symm

/-- Quantity residuals evaluate to the actual quantity preservation equation's difference. -/
theorem quantityStructureLinearResidual_aeval (M : StateMatrices R i.onSort m n)
    (q : T₀.signature.Quantity) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.quantityArity q).inputs)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs) (quantityStructureLinearResidual i A B M q j) =
      M.toNatural.app S _ ((A.toStructure S).quantity q xs) j -
        (i.translation.operation (.quantity q)).totalValue (B.toStructure S)
          ((xs.map (M.toNatural.app S)).mapSorts i.onSort) j := by
  rw [quantityStructureLinearResidual, map_sub, NaturalLinearStateFamily.app_naturality,
    M.translatedTerm_aeval i B _ S xs j]
  congr 2
  funext k
  exact (A.toStructure_quantity_aeval S q xs k).symm

/-- Before imposing endpoint Laws: all-algebra preservation is exactly zero translated primitive residuals. -/
theorem structureLinearPreservesAll_iff_residual_zero (M : StateMatrices R i.onSort m n) :
    StructureLinearPreservesAll i A B M.toNatural ↔
      (∀ f j, totalStructureLinearResidual i A B M f j = 0) ∧
      (∀ q j, quantityStructureLinearResidual i A B M q j = 0) := by
  constructor
  · intro preserves
    constructor
    · intro f j
      let P := MvPolynomial (InputCoordinate m (T₀.signature.totalArity f).inputs) R
      let xs := universalAssignment (R := R) (m := m) (T₀.signature.totalArity f).inputs
      have same := Term.evaluates_unique (B.toStructure P)
        (i.translation.operation (.total f)) _ ((preserves P).1 f xs)
        (Term.evaluates_totalValue _ _ _)
      have evaluated := totalStructureLinearResidual_aeval i A B M f P xs j
      dsimp only [P, xs, universalAssignment] at evaluated
      rw [Equiv.apply_symm_apply, aeval_X_left_apply] at evaluated
      exact evaluated.trans (sub_eq_zero.mpr (congrFun same j))
    · intro q j
      let P := MvPolynomial (InputCoordinate m (T₀.signature.quantityArity q).inputs) R
      let xs := universalAssignment (R := R) (m := m) (T₀.signature.quantityArity q).inputs
      have same := Term.evaluates_unique (B.toStructure P)
        (i.translation.operation (.quantity q)) _ ((preserves P).2 q xs)
        (Term.evaluates_totalValue _ _ _)
      have evaluated := quantityStructureLinearResidual_aeval i A B M q P xs j
      dsimp only [P, xs, universalAssignment] at evaluated
      rw [Equiv.apply_symm_apply, aeval_X_left_apply] at evaluated
      exact evaluated.trans (sub_eq_zero.mpr (congrFun same j))
  · rintro ⟨total_zero, quantity_zero⟩ S inst alg
    refine ⟨?_, ?_⟩
    · intro f xs
      have same : M.toNatural.app S _ ((A.toStructure S).total f xs) =
          (i.translation.operation (.total f)).totalValue (B.toStructure S)
            ((xs.map (M.toNatural.app S)).mapSorts i.onSort) := by
        funext j
        have evaluated := totalStructureLinearResidual_aeval i A B M f S xs j
        rw [total_zero f j, map_zero] at evaluated
        exact sub_eq_zero.mp evaluated.symm
      change (i.translation.operation (.total f)).Evaluates (B.toStructure S)
        ((xs.map (M.toNatural.app S)).mapSorts i.onSort)
        (M.toNatural.app S (T₀.signature.totalArity f).output ((A.toStructure S).total f xs))
      rw [same]
      exact Term.evaluates_totalValue _ _ _
    · intro q xs
      have same : M.toNatural.app S _ ((A.toStructure S).quantity q xs) =
          (i.translation.operation (.quantity q)).totalValue (B.toStructure S)
            ((xs.map (M.toNatural.app S)).mapSorts i.onSort) := by
        funext j
        have evaluated := quantityStructureLinearResidual_aeval i A B M q S xs j
        rw [quantity_zero q j, map_zero] at evaluated
        exact sub_eq_zero.mp evaluated.symm
      change (i.translation.operation (.quantity q)).Evaluates (B.toStructure S)
        ((xs.map (M.toNatural.app S)).mapSorts i.onSort)
        (M.toNatural.app S (T₀.signature.quantityArity q).output ((A.toStructure S).quantity q xs))
      rw [same]
      exact Term.evaluates_totalValue _ _ _

/-- Before imposing endpoint Laws: all actual primitive equations are equivalent to all monomial coefficient equations. -/
theorem structureLinearPreservesAll_iff_coeff_zero (M : StateMatrices R i.onSort m n) :
    StructureLinearPreservesAll i A B M.toNatural ↔
      (∀ f j d, coeff d (totalStructureLinearResidual i A B M f j) = 0) ∧
      (∀ q j d, coeff d (quantityStructureLinearResidual i A B M q j) = 0) := by
  rw [structureLinearPreservesAll_iff_residual_zero]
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

end SHIGURE.PolynomialRealizations
