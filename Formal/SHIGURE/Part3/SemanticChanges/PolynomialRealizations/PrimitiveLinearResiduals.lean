import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateCoefficientTransport

/-! # Translated primitive preservation as polynomial residuals

Theorem 7.8 uses the difference between the state matrix applied to a source
primitive and the actual translated target term at the linearly mapped inputs.
Every output coordinate is retained, including in rank zero.

## Implementation notes

The linear polynomial substitution is the existing matrix's natural map on the
generic polynomial algebra. The right side uses the actual Part I translation
and `termPolynomial`; there is no second syntax or primitive interpretation.
All empty-relation/partial-operation assumptions are those of the polynomial
realization in Chapter 7.5. No restriction on the primitive symbol sets is used.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁)

/-- Generic typed inputs, before applying the state comparison or translating sorts. -/
def universalAssignment (Γ : List T₀.signature.SortType) :
    Assignment (fun s => Fin (m s) → MvPolynomial (InputCoordinate m Γ) R) Γ :=
  (assignmentCoordinatesEquiv m _ Γ).symm X

/-- The exact linear substitution at each translated typed input position. -/
def StateMatrices.translatedAssignment (M : StateMatrices R i.onSort m n)
    (Γ : List T₀.signature.SortType) :
    Assignment (fun t => Fin (n t) → MvPolynomial (InputCoordinate m Γ) R)
      (Γ.map i.onSort) :=
  ((universalAssignment (R := R) (m := m) Γ).map
    (M.toNatural.app (MvPolynomial (InputCoordinate m Γ) R))).mapSorts i.onSort

/-- The translated assignment yields the substitution consumed by `MvPolynomial.aeval`. -/
def StateMatrices.linearSubstitution (M : StateMatrices R i.onSort m n)
    (Γ : List T₀.signature.SortType) :
    InputCoordinate n (Γ.map i.onSort) → MvPolynomial (InputCoordinate m Γ) R :=
  assignmentCoordinatesEquiv n _ _ (M.translatedAssignment i Γ)

/-- Evaluating the generic linear input tuple gives the actual mapped input tuple. -/
theorem StateMatrices.translatedAssignment_aeval (M : StateMatrices R i.onSort m n)
    {Γ : List T₀.signature.SortType} (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) Γ) :
    (M.translatedAssignment i Γ).map
      (fun _ p => (aeval (assignmentCoordinatesEquiv m S Γ xs)) ∘ p) =
      (xs.map (M.toNatural.app S)).mapSorts i.onSort := by
  apply Assignment.ext_mapSorts i.onSort
  intro s v
  funext j
  simp only [Assignment.map_apply, Assignment.mapSorts_apply,
    StateMatrices.translatedAssignment, Function.comp_apply]
  rw [NaturalLinearStateFamily.app_naturality]
  congr 1
  funext k
  exact aeval_X _ _

variable [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]

/-- Substituting linear polynomials into the actual target term recovers its semantic value. -/
theorem StateMatrices.translatedTerm_aeval (M : StateMatrices R i.onSort m n)
    (B : NaturalStructure R T₁.signature n) {Γ : List T₀.signature.SortType}
    {s : T₁.signature.SortType} (t : Term T₁.signature (Γ.map i.onSort) s)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) Γ) (j : Fin (n s)) :
    aeval (assignmentCoordinatesEquiv m S Γ xs)
      (aeval (M.linearSubstitution i Γ) (B.termPolynomial t j)) =
      t.totalValue (B.toStructure S) ((xs.map (M.toNatural.app S)).mapSorts i.onSort) j := by
  rw [StateMatrices.linearSubstitution, B.termPolynomial_aeval]
  have h := (B.structureMap (aeval (assignmentCoordinatesEquiv m S Γ xs))).totalValue_map
    t (M.translatedAssignment i Γ)
  change (fun k => aeval (assignmentCoordinatesEquiv m S Γ xs)
    (t.totalValue (B.toStructure _) (M.translatedAssignment i Γ) k)) =
      t.totalValue (B.toStructure S) ((M.translatedAssignment i Γ).map
        (fun _ p => (aeval (assignmentCoordinatesEquiv m S Γ xs)) ∘ p)) at h
  rw [M.translatedAssignment_aeval i S xs] at h
  exact congrFun h j

omit [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial] in
/-- Entrywise matrix transport commutes with its action on polynomial vectors. -/
theorem StateMatrices.polynomial_app_map {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (f : R →+* R') {ι : Type u}
    (s : T₀.signature.SortType) (p : Fin (m s) → MvPolynomial ι R)
    (j : Fin (n (i.onSort s))) :
    (M.map f).toNatural.app (MvPolynomial ι R') s (fun k => MvPolynomial.map f (p k)) j =
      MvPolynomial.map f (M.toNatural.app (MvPolynomial ι R) s p j) := by
  simp only [StateMatrices.toNatural, NaturalLinearStateFamily.app,
    ConstrainedChanges.PolynomialNaturalMaps.evaluateMatrix, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, StateMatrices.map_apply,
    map_sum, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

omit [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial] in
/-- Every linear input polynomial transports by the original coefficient ring map. -/
theorem StateMatrices.linearSubstitution_map {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (f : R →+* R')
    (Γ : List T₀.signature.SortType) :
    (M.map f).linearSubstitution i Γ =
      fun c => MvPolynomial.map f (M.linearSubstitution i Γ c) := by
  have h : (M.map f).translatedAssignment i Γ =
      (M.translatedAssignment i Γ).map (fun _ p => MvPolynomial.map f ∘ p) := by
    apply Assignment.ext_mapSorts i.onSort
    intro s v
    funext j
    simp only [StateMatrices.translatedAssignment, Assignment.mapSorts_apply,
      Assignment.map_apply, Function.comp_apply]
    rw [← M.polynomial_app_map i f]
    congr 1
    funext k
    exact (MvPolynomial.map_X f _).symm
  exact congrArg (assignmentCoordinatesEquiv n _ _) h

variable [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)

/-- Theorem 7.8: every output residual of an ordinary primitive and its actual translation. -/
def totalLinearResidual (M : StateMatrices R i.onSort m n) (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    MvPolynomial (InputCoordinate m (T₀.signature.totalArity f).inputs) R :=
  M.toNatural.app _ _ (A.val.coefficients.total f) j -
    aeval (M.linearSubstitution i (T₀.signature.totalArity f).inputs)
      (show MvPolynomial (InputCoordinate n
        ((T₀.signature.totalArity f).inputs.map i.onSort)) R from
        B.val.termPolynomial (i.translation.operation (.total f)) j)

/-- Theorem 7.8: every quantity output, including the designated value-sort comparison. -/
def quantityLinearResidual (M : StateMatrices R i.onSort m n) (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    MvPolynomial (InputCoordinate m (T₀.signature.quantityArity q).inputs) R :=
  M.toNatural.app _ _ (A.val.coefficients.quantity q) j -
    aeval (M.linearSubstitution i (T₀.signature.quantityArity q).inputs)
      (show MvPolynomial (InputCoordinate n
        ((T₀.signature.quantityArity q).inputs.map i.onSort)) R from
        B.val.termPolynomial (i.translation.operation (.quantity q)) j)

/-- Evaluation is exactly the difference in the original translated total-operation equation. -/
theorem totalLinearResidual_aeval (M : StateMatrices R i.onSort m n)
    (f : T₀.signature.Total) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.totalArity f).inputs)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs) (totalLinearResidual i A B M f j) =
      M.toNatural.app S _ ((A.evaluate S).obj.total f xs) j -
        (i.translation.operation (.total f)).totalValue (B.evaluate S).obj
          ((xs.map (M.toNatural.app S)).mapSorts i.onSort) j := by
  rw [totalLinearResidual, map_sub, NaturalLinearStateFamily.app_naturality,
    M.translatedTerm_aeval i B.val _ S xs j]
  congr 2
  funext k
  exact (A.val.toStructure_total_aeval S f xs k).symm

/-- Quantity residuals evaluate to the actual quantity preservation equation's difference. -/
theorem quantityLinearResidual_aeval (M : StateMatrices R i.onSort m n)
    (q : T₀.signature.Quantity) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.quantityArity q).inputs)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs) (quantityLinearResidual i A B M q j) =
      M.toNatural.app S _ ((A.evaluate S).obj.quantity q xs) j -
        (i.translation.operation (.quantity q)).totalValue (B.evaluate S).obj
          ((xs.map (M.toNatural.app S)).mapSorts i.onSort) j := by
  rw [quantityLinearResidual, map_sub, NaturalLinearStateFamily.app_naturality,
    M.translatedTerm_aeval i B.val _ S xs j]
  congr 2
  funext k
  exact (A.val.toStructure_quantity_aeval S q xs k).symm

/-- Arbitrary coefficient maps transport the complete translated total-operation residual. -/
theorem totalLinearResidual_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    totalLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) f j =
      MvPolynomial.map g (totalLinearResidual i A B M f j) := by
  simp only [totalLinearResidual, NaturalModel.baseChange_val,
    NaturalStructure.coefficients_baseChange, CoefficientStructure.map,
    NaturalStructure.termPolynomial_baseChange, StateMatrices.polynomial_app_map,
    StateMatrices.linearSubstitution_map, aeval_eq_bind₁, map_sub, map_bind₁]

/-- Arbitrary coefficient maps also transport every translated quantity residual. -/
theorem quantityLinearResidual_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    quantityLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) q j =
      MvPolynomial.map g (quantityLinearResidual i A B M q j) := by
  simp only [quantityLinearResidual, NaturalModel.baseChange_val,
    NaturalStructure.coefficients_baseChange, CoefficientStructure.map,
    NaturalStructure.termPolynomial_baseChange, StateMatrices.polynomial_app_map,
    StateMatrices.linearSubstitution_map, aeval_eq_bind₁, map_sub, map_bind₁]

/-- The total residual transports each individual monomial coefficient. -/
theorem totalLinearResidual_coeff_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output)))
    (d : InputCoordinate m (T₀.signature.totalArity f).inputs →₀ ℕ) :
    coeff d (totalLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) f j) =
      g (coeff d (totalLinearResidual i A B M f j)) := by
  rw [totalLinearResidual_baseChange, coeff_map]

/-- The quantity residual transports each individual monomial coefficient. -/
theorem quantityLinearResidual_coeff_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output)))
    (d : InputCoordinate m (T₀.signature.quantityArity q).inputs →₀ ℕ) :
    coeff d (quantityLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) q j) =
      g (coeff d (quantityLinearResidual i A B M q j)) := by
  rw [quantityLinearResidual_baseChange, coeff_map]

end SHIGURE.PolynomialRealizations
