import Formal.SHIGURE.Part4.Ariadne.PastingSuffix

/-! # Actual comparisons for an oriented rewrite of Setting 11.1

## Implementation notes

A negative application uses the inverse comparison, with the same
suffix. The value on a face cochain changes sign. The initial context
has already been traversed, so it contributes no target transport.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

variable {a b : Path x y}

/-- The actual vertical comparison of one rewrite. -/
def move : Step K.toFaces a b → Vertical (p ⋙ q) (X y)
  | .positive f _ r => H.suffix f r
  | .negative f _ r => (H.suffix f r)⁻¹

/-- Oriented contribution to the sum in Construction 11.2. -/
def weight (R : Selection p q X) {K : Cells V} (c : ∀ f : K.F, R.A (K.tgt f)) :
    Step K.toFaces a b → R.A y
  | .positive f _ r => R.rho r (c f)
  | .negative f _ r => -R.rho r (c f)

/-- Commutativity of an arrow with an automorphism implies
commutativity with its inverse. -/
private theorem inv_comm {T : E} (u : Aut T) (v : T ⟶ T) (h : v ≫ u.hom = u.hom ≫ v) :
    v ≫ u.inv = u.inv ≫ v := by
  apply (cancel_mono u.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    h, Iso.inv_hom_id_assoc]

/-- Both orientations commute with all kernel actions at the endpoint. -/
theorem move_central (e : Step K.toFaces a b) (c : R.A y) :
    R.act c ≫ arrow (H.move e) = arrow (H.move e) ≫ R.act c := by
  cases e with
  | positive f _ r => exact H.suffix_central f r c
  | negative f _ r => exact inv_comm (H.suffix f r).val _ (H.suffix_central f r c)

end Frame
end SHIGURE.Ariadne
