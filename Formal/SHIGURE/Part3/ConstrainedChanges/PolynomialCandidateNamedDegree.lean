import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedReduct

/-! # Degree bounds for the named sheaf reduct of Theorem 8.6

## Implementation notes

Construction 7.5 retains the ordered inputs of a named primitive, including
repetitions. Its translation applies that primitive to variables. The
structural estimate of Proposition 7.9 therefore suffices for the original
degree bound of Definition 8.5. This approach leaves the sheaf input
coproducts and their base changes to the existing interpretation functor.
-/

universe u

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry PolynomialRealizations

attribute [local instance] FixedShared.emptyTheoryRelIsEmpty FixedShared.emptyTheoryPartialIsEmpty

/-- API for the named translation of Construction 7.5. In the weight
estimate of Proposition 7.9 the maximum for an ordered list of variables
is at most one, including the empty input of a nullary primitive. -/
private theorem namedArgumentWeight {S : Type u} (Γ : List S) :
    termArgumentMaximum Γ (fun _ => 1) ≤ 1 := by
  induction Γ with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => exact max_le le_rfl ih

/-- API for Theorem 8.6. A total operation of Definition 8.5 reindexed
along the arity equality supplied by its names in Construction 7.5
has weight at most its original bound. -/
private theorem namedTotalWeight {L : Signature.{u}} [IsEmpty L.Partial]
    (d : PrimitiveDegreeBounds L) (f : L.Total) {a : Arity L.SortType}
    (h : L.totalArity f = a) :
    d.termWeight (Term.reindexedApp (Γ := a.inputs) (.total f) h (fun i => .var i)) ≤
      d.total f := by
  subst a
  exact (Nat.mul_le_mul_left (d.total f) (namedArgumentWeight (L.totalArity f).inputs)).trans_eq
    (Nat.mul_one _)

/-- API for Theorem 8.6. The quantity arity from Construction 7.5
retains its own bound from Definition 8.5 under the same reindexing
of the input variables as a total operation. -/
private theorem namedQuantityWeight {L : Signature.{u}} [IsEmpty L.Partial]
    (d : PrimitiveDegreeBounds L) (q : L.Quantity) {a : Arity L.SortType}
    (h : L.quantityArity q = a) :
    d.termWeight (Term.reindexedApp (Γ := a.inputs) (.quantity q) h (fun i => .var i)) ≤
      d.quantity q := by
  subst a
  exact (Nat.mul_le_mul_left (d.quantity q)
    (namedArgumentWeight (L.quantityArity q).inputs)).trans_eq (Nat.mul_one _)

/-- Theorem 8.6, step 5. For the finite ambient sorts and total
polynomial vocabulary of Definition 8.5, restricting a locally free
model along the names of Construction 7.5 preserves the declared
degree bounds. Proposition 7.9 supplies the affine frames locally. -/
theorem namedDegree {X : Scheme.{u}} {K : Signature.{u}} {T : Theory.{u}}
    [IsEmpty K.Rel] [IsEmpty K.Partial] [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [Finite T.signature.SortType] (names : SignatureNames K T.signature)
    (A : LocallyFreePolynomialModels X T) (d : PrimitiveDegreeBounds T.signature)
    (bounded : A.str.HasDegreeBounds d.toSheaf) :
    (A.interpretationPullback (names.toInterpretation (T := T))).str.HasDegreeBounds
      (d.restrict names).toSheaf := by
  apply (A.interpretationPullback_hasDegreeBounds_iff (names.toInterpretation (T := T))
    (d.restrict names).toSheaf).2
  apply SheafTranslationDegreeAt.of_termWeight (names.toInterpretation (T := T))
    A (d.restrict names) d bounded
  · intro f
    exact namedTotalWeight d (names.onTotal f) (names.totalArity f).symm
  · intro q
    exact namedQuantityWeight d (names.onQuantity q) (names.quantityArity q).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
