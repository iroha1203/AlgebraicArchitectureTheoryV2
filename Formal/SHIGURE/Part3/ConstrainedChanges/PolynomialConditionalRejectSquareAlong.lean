/-! # Transport rejection of a predicate along equal components -/

universe u v

namespace SHIGURE.PolynomialRealizations

/-- Equal components satisfy the same compatibility predicate. -/
theorem rejectSquareAlong {A : Sort u} {B : Sort v} (P : A → B → Prop)
    {left left' : A} {right right' : B} (hleft : left = left') (hright : right = right')
    (reject : ¬ P left' right') : ¬ P left right := by
  cases hleft
  cases hright
  exact reject

end SHIGURE.PolynomialRealizations
