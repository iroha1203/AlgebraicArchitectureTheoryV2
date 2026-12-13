import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport

/-! # Reading just the coefficient block of one retained primitive -/

universe u
namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  {rank : sig.SortType → ℕ} (d : PrimitiveDegreeBounds sig)
  (a b : BoundedPrimitiveCoefficientIndex rank d → R)

/-- A total operation on all algebras depends only on its own labelled coefficients. -/
theorem bounded_total_congr (f : sig.Total)
    (h : ∀ j m, a (.inl ⟨f, j, m⟩) = b (.inl ⟨f, j, m⟩)) :
    (boundedPrimitivePolynomialEquiv d a).val.total f =
      (boundedPrimitivePolynomialEquiv d b).val.total f := by
  rw [boundedPrimitivePolynomialEquiv_val, boundedPrimitivePolynomialEquiv_val]
  apply congrArg evaluate
  funext j
  exact congrArg (fun c => (boundedPolynomialEquiv R _ (d.total f) c).val)
    (funext (h j.down))

/-- Reading a retained quantity does not use any other primitive's coordinates. -/
theorem bounded_quantity_congr (q : sig.Quantity)
    (h : ∀ j m, a (.inr ⟨q, j, m⟩) = b (.inr ⟨q, j, m⟩)) :
    (boundedPrimitivePolynomialEquiv d a).val.quantity q =
      (boundedPrimitivePolynomialEquiv d b).val.quantity q := by
  rw [boundedPrimitivePolynomialEquiv_val, boundedPrimitivePolynomialEquiv_val]
  apply congrArg evaluate
  funext j
  exact congrArg (fun c => (boundedPolynomialEquiv R _ (d.quantity q) c).val)
    (funext (h j.down))

end SHIGURE.PolynomialRealizations
