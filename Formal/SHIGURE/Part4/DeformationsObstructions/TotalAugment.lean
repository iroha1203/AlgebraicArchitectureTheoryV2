import Formal.SHIGURE.Part4.DeformationsObstructions.TotalComplex

/-! # Augmenting every cover row by an internal complex -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

/-- The restrictions from the internal complex, with no exactness hypothesis. -/
structure Augmentation (B : Grid.{w}) (K : CochainComplex Ab.{w} ℕ) where
  /-- Simultaneous restrictions to cover members. -/
  restrict : ∀ q, K.X q →+ B.X 0 q
  /-- Restrictions agree on every double overlap. -/
  closed : ∀ q a, B.h 0 q (restrict q a) = 0
  /-- The internal differential commutes with restriction. -/
  natural : ∀ q a, B.v 0 q (restrict q a) = restrict (q+1) (K.d q (q+1) a)

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- Include a global cochain at the end of the diagonal in cover degree zero.
Here q counts internal degrees removed at the lower end. -/
def insert : ∀ n q j, q+n = j → (K.X j →+ B.diag n q)
  | 0, q, _, rfl => E.restrict q
  | n+1, q, j, e => (B.rest n q).comp (insert n (q+1) j (by omega))

/-- At the last summand this is ordinary restriction. -/
theorem insert_zero (q : ℕ) (x : K.X q) : E.insert 0 q q rfl x = E.restrict q x := rfl

/-- Positive length places the same map one summand deeper. -/
theorem insert_succ (n q j : ℕ) (e : q+(n+1) = j) (x : K.X j) :
    E.insert (n+1) q j e x = B.rest n q (E.insert n (q+1) j (by omega) x) := rfl

end Augmentation

end SHIGURE.Totalization
