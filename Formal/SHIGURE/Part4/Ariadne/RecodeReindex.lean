import Formal.SHIGURE.Part4.Ariadne.RecodeData
import Formal.SHIGURE.Part4.Ariadne.UnifyInverse
import Mathlib.CategoryTheory.InducedCategory

/-! # Transporting coordinates along an object bijection in Theorem 11.7

## Implementation notes

Use the induced category so that an arrow in a new basis carries exactly
the old arrow between the represented objects. A basis can use an index
type in another universe, with no finiteness requirement on that type.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open CategoryTheory
variable {A X Y : Type*} [Category A] [Category X]

/-- Compose two coordinate systems with strict inverses. -/
def chain [Category Y] (P : Coding A X) (Q : Coding X Y) : Coding A Y where
  put := P.put ⋙ Q.put
  get := Q.get ⋙ P.get
  put_get := by
    change P.put ⋙ (Q.put ⋙ Q.get) ⋙ P.get = _
    rw [Q.put_get]
    exact P.put_get
  get_put := by
    change Q.get ⋙ (P.get ⋙ P.put) ⋙ Q.put = _
    rw [P.get_put]
    exact Q.get_put

/-- Transport all the morphisms along the new names for the objects. -/
def reindex (e : Y ≃ X) : Coding X (InducedCategory X e) where
  put := Unify.inverse (inducedFunctor e) e.bijective (fullyFaithfulInducedFunctor e)
  get := inducedFunctor e
  put_get := Unify.inverse_comp (inducedFunctor e) e.bijective (fullyFaithfulInducedFunctor e)
  get_put := Unify.comp_inverse (inducedFunctor e) e.bijective (fullyFaithfulInducedFunctor e)

/-- Comparing two relabelings of the same system just reads the old labels
and applies the new coordinates. -/
theorem reindex_change {Z : Type*} (P : Coding A X) (e : Y ≃ X) (f : Z ≃ X) :
    changeTo (chain P (reindex e)) (chain P (reindex f)) ⋙ inducedFunctor f =
      inducedFunctor e := by
  change (reindex e).get ⋙ (P.get ⋙ P.put) ⋙ ((reindex f).put ⋙ (reindex f).get) = _
  rw [P.get_put, (reindex f).put_get]
  rfl

end SHIGURE.Ariadne.Recode
