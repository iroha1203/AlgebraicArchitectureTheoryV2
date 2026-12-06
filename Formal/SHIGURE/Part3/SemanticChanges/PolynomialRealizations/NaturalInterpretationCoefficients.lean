import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientReadout
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual polynomial coefficients of general interpretation pullback

General Part I replacement terms determine the primitive polynomials of the
independently defined natural model pullback. Its variable rename uses the
original ordered input positions, including repeated and identified sorts and
empty input contexts. Strict bindings are evaluated by the original term API.

## Implementation notes

Native graph comparison first identifies the actual pulled operation with its
replacement term on every coefficient algebra. Generic extraction then gives
the polynomial formula. Identity and composition use the original model
pullback equalities, while arbitrary coefficient maps use scalar restriction.
-/

universe u

namespace SHIGURE.Interpretation

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Partial] [IsEmpty T.signature.Partial]

/-- The original total evaluator agrees with the translated term in the native model pullback. -/
theorem totalValue_pullback (i : Interpretation S T) (B : Structure T.signature)
    (model : T.Holds B) {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term S.signature Γ s) (xs : Assignment (i.pullbackStructure B model).carrier Γ) :
    t.totalValue (i.pullbackStructure B model) xs =
      (i.translation.term t).totalValue B (xs.mapSorts i.onSort) :=
  Term.evaluates_unique B _ _
    ((i.pullback_evaluates_iff B model t xs _).1
      (Term.evaluates_totalValue (i.pullbackStructure B model) t xs))
    (Term.evaluates_totalValue B (i.translation.term t) (xs.mapSorts i.onSort))

end SHIGURE.Interpretation

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- The actual interpreted total operation evaluates its original replacement term at all typed positions. -/
theorem NaturalModel.interpretationPullback_total_app (i : Interpretation S T)
    (A : NaturalModel R T rank) (U : Type u) [CommRing U] [Algebra R U]
    (f : S.signature.Total)
    (x : InputCoordinate (rank ∘ i.onSort) (S.signature.totalArity f).inputs → U)
    (j : Fin (rank (i.onSort (S.signature.totalArity f).output))) :
    ((A.interpretationPullback i).val.total f).app U x ⟨j⟩ =
      (A.val.termMap (i.translation.operation (.total f))).app U
        (x ∘ (restrictionInputEquiv i.onSort rank (S.signature.totalArity f).inputs).symm)
        ⟨j⟩ := by
  let xs := (assignmentCoordinatesEquiv (rank ∘ i.onSort) U
    (S.signature.totalArity f).inputs).symm x
  have tuple :
      (assignmentCoordinatesEquiv rank U
        ((S.signature.totalArity f).inputs.map i.onSort)).symm
          (x ∘ (restrictionInputEquiv i.onSort rank (S.signature.totalArity f).inputs).symm) =
        xs.mapSorts i.onSort := by
    apply (assignmentCoordinatesEquiv rank U _).injective
    rw [Equiv.apply_symm_apply, assignmentCoordinatesEquiv_mapSorts]
    simp only [xs, Equiv.apply_symm_apply]
  change (i.pullback.obj (A.evaluate U)).obj.total f xs j =
    (i.translation.operation (.total f)).totalValue (A.val.toStructure U) _ j
  let value := (i.translation.operation (.total f)).totalValue
    (A.evaluate U).obj (xs.mapSorts i.onSort)
  have graph : (i.pullback.obj (A.evaluate U)).obj.Graph (.total f) xs value :=
    (i.pullback_graph_iff (A.evaluate U).obj (A.evaluate U).property
      (.total f) xs value).2
        (Term.evaluates_totalValue (A.evaluate U).obj
          (i.translation.operation (.total f)) (xs.mapSorts i.onSort))
  have nativeEq : (i.pullback.obj (A.evaluate U)).obj.total f xs = value :=
    (Structure.graph_total_iff (i.pullback.obj (A.evaluate U)).obj f xs value).1 graph
  exact (congrFun nativeEq j).trans
    (congrArg (fun es =>
      (i.translation.operation (.total f)).totalValue (A.val.toStructure U) es j) tuple.symm)

/-- Actual quantities use their own replacement terms and retain every original input position. -/
theorem NaturalModel.interpretationPullback_quantity_app (i : Interpretation S T)
    (A : NaturalModel R T rank) (U : Type u) [CommRing U] [Algebra R U]
    (q : S.signature.Quantity)
    (x : InputCoordinate (rank ∘ i.onSort) (S.signature.quantityArity q).inputs → U)
    (j : Fin (rank (i.onSort (S.signature.quantityArity q).output))) :
    ((A.interpretationPullback i).val.quantity q).app U x ⟨j⟩ =
      (A.val.termMap (i.translation.operation (.quantity q))).app U
        (x ∘ (restrictionInputEquiv i.onSort rank (S.signature.quantityArity q).inputs).symm)
        ⟨j⟩ := by
  let xs := (assignmentCoordinatesEquiv (rank ∘ i.onSort) U
    (S.signature.quantityArity q).inputs).symm x
  have tuple :
      (assignmentCoordinatesEquiv rank U
        ((S.signature.quantityArity q).inputs.map i.onSort)).symm
          (x ∘ (restrictionInputEquiv i.onSort rank (S.signature.quantityArity q).inputs).symm) =
        xs.mapSorts i.onSort := by
    apply (assignmentCoordinatesEquiv rank U _).injective
    rw [Equiv.apply_symm_apply, assignmentCoordinatesEquiv_mapSorts]
    simp only [xs, Equiv.apply_symm_apply]
  change (i.pullback.obj (A.evaluate U)).obj.quantity q xs j =
    (i.translation.operation (.quantity q)).totalValue (A.val.toStructure U) _ j
  let value := (i.translation.operation (.quantity q)).totalValue
    (A.evaluate U).obj (xs.mapSorts i.onSort)
  have graph : (i.pullback.obj (A.evaluate U)).obj.Graph (.quantity q) xs value :=
    (i.pullback_graph_iff (A.evaluate U).obj (A.evaluate U).property
      (.quantity q) xs value).2
        (Term.evaluates_totalValue (A.evaluate U).obj
          (i.translation.operation (.quantity q)) (xs.mapSorts i.onSort))
  have nativeEq : (i.pullback.obj (A.evaluate U)).obj.quantity q xs = value :=
    (Structure.graph_quantity_iff (i.pullback.obj (A.evaluate U)).obj q xs value).1 graph
  exact (congrFun nativeEq j).trans
    (congrArg (fun es =>
      (i.translation.operation (.quantity q)).totalValue (A.val.toStructure U) es j) tuple.symm)

/-- Generic total coefficients are exactly those of the actual replacement term, with a position rename. -/
theorem NaturalModel.interpretationPullback_coefficients_total (i : Interpretation S T)
    (A : NaturalModel R T rank) (f : S.signature.Total)
    (j : Fin (rank (i.onSort (S.signature.totalArity f).output))) :
    (A.interpretationPullback i).val.coefficients.total f j =
      rename (restrictionInputEquiv i.onSort rank (S.signature.totalArity f).inputs).symm
        (A.val.termPolynomial (i.translation.operation (.total f)) j) := by
  change ((A.interpretationPullback i).val.total f).app _ X ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_total_app]
  rw [← evaluate_extract_apply]
  rfl

/-- Generic quantity coefficients are extracted from the original quantity replacement on the generic algebra. -/
theorem NaturalModel.interpretationPullback_coefficients_quantity (i : Interpretation S T)
    (A : NaturalModel R T rank) (q : S.signature.Quantity)
    (j : Fin (rank (i.onSort (S.signature.quantityArity q).output))) :
    (A.interpretationPullback i).val.coefficients.quantity q j =
      rename (restrictionInputEquiv i.onSort rank (S.signature.quantityArity q).inputs).symm
        (A.val.termPolynomial (i.translation.operation (.quantity q)) j) := by
  change ((A.interpretationPullback i).val.quantity q).app _ X ⟨j⟩ = _
  rw [NaturalModel.interpretationPullback_quantity_app]
  rw [← evaluate_extract_apply]
  rfl

/-- Equal structures identify total-term evaluation in the pullback polynomial API. -/
private theorem term_totalValue_heq {sig : Signature.{u}} [IsEmpty sig.Partial]
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    {B C : Structure sig} (h : B = C) : HEq (t.totalValue B) (t.totalValue C) := by
  cases h
  rfl

/-- Every original term, including strict binding, has the same translated generic polynomial. -/
theorem NaturalModel.interpretationPullback_termPolynomial (i : Interpretation S T)
    (A : NaturalModel R T rank) {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s))) :
    (A.interpretationPullback i).val.termPolynomial t j =
      rename (restrictionInputEquiv i.onSort rank Γ).symm
        (A.val.termPolynomial (i.translation.term t) j) := by
  let P := MvPolynomial (InputCoordinate (rank ∘ i.onSort) Γ) R
  let xs := (assignmentCoordinatesEquiv (rank ∘ i.onSort) P Γ).symm X
  have h := A.val.termPolynomial_aeval (i.translation.term t) P (xs.mapSorts i.onSort) j
  rw [assignmentCoordinatesEquiv_mapSorts] at h
  simp only [xs, Equiv.apply_symm_apply] at h
  change t.totalValue ((A.interpretationStructure i).toStructure P) xs j = _
  have totalFnEq :
      t.totalValue ((A.interpretationStructure i).toStructure P) =
        t.totalValue ((i.pullback.obj (A.evaluate P)).obj) :=
    eq_of_heq (term_totalValue_heq
      (B := (A.interpretationStructure i).toStructure P)
      (C := (i.pullback.obj (A.evaluate P)).obj) t
      (A.interpretationStructure_toStructure i P))
  exact (congrFun (congrFun totalFnEq xs) j).trans
    ((congrFun (i.totalValue_pullback (A.evaluate P).obj (A.evaluate P).property t xs) j).trans
      h.symm)

/-- The whole independent natural model is fixed by the identity interpretation. -/
theorem NaturalModel.interpretationPullback_identity (A : NaturalModel R T rank) :
    A.interpretationPullback (Interpretation.identity T) = A := by
  apply Subtype.ext
  apply NaturalStructure.eq_of_toStructure_eq
  intro U inst alg
  change ((A.interpretationPullback (Interpretation.identity T)).evaluate U).obj =
    (A.evaluate U).obj
  rw [NaturalModel.interpretationPullback_evaluate, Interpretation.pullback_identity]
  rfl

/-- Successive general translations agree as whole natural models with the native composite. -/
theorem NaturalModel.interpretationPullback_comp {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rankV : V.signature.SortType → ℕ}
    (v : Interpretation T V) (i : Interpretation S T) (A : NaturalModel R V rankV) :
    A.interpretationPullback (v.comp i) =
      (A.interpretationPullback v).interpretationPullback i := by
  apply Subtype.ext
  apply NaturalStructure.eq_of_toStructure_eq
  intro U inst alg
  change ((A.interpretationPullback (v.comp i)).evaluate U).obj =
    (((A.interpretationPullback v).interpretationPullback i).evaluate U).obj
  simp only [NaturalModel.interpretationPullback_evaluate,
    Interpretation.pullback_comp, Functor.comp_obj]

/-- General interpretation pullback commutes with every coefficient map, including nonflat maps. -/
theorem NaturalModel.interpretationPullback_baseChange {R' : Type u} [CommRing R']
    (i : Interpretation S T) (A : NaturalModel R T rank) (f : R →+* R') :
    (A.baseChange f).interpretationPullback i = (A.interpretationPullback i).baseChange f := by
  apply Subtype.ext
  apply NaturalStructure.ext
  · funext op
    apply NaturalMap.ext
    intro U inst alg
    rfl
  · funext q
    apply NaturalMap.ext
    intro U inst alg
    rfl

/-- The full coefficient structure of the actual pulled model is mapped coefficient by coefficient. -/
theorem NaturalModel.interpretationPullback_coefficients_baseChange {R' : Type u} [CommRing R']
    (i : Interpretation S T) (A : NaturalModel R T rank) (f : R →+* R') :
    ((A.baseChange f).interpretationPullback i).val.coefficients =
      (A.interpretationPullback i).val.coefficients.map f := by
  rw [NaturalModel.interpretationPullback_baseChange]
  exact NaturalStructure.coefficients_baseChange _ f

end SHIGURE.PolynomialRealizations
