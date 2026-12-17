import Formal.SHIGURE.Part4.Ariadne.ConjugateVertical
import Formal.SHIGURE.Part4.Ariadne.ReferenceKernel
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Changing the object of a projection kernel in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  (R : Selection p q X) (T : Selection p q Y)

/-- Theorem 11.9. Give the conjugation in the additive coordinates
of two independently named vertices. -/
def kernel (e : X x ≅ Y x') : R.A x ≃+ T.A x' :=
  (R.coordinates x).trans ((vertical p e).toAdditive.trans (T.coordinates x').symm)

/-- The square for the correction acting on the chosen object. -/
theorem act (e : X x ≅ Y x') (a : R.A x) :
    e.hom ≫ T.act (kernel R T e a) = R.act a ≫ e.hom :=
  square e (R.vertical a)

/-- A correction passes the forbidden-edge test precisely when
its image does, since the value zero is preserved and reflected. -/
theorem zero (e : X x ≅ Y x') (a : R.A x) :
    kernel R T e a = 0 ↔ a = 0 := map_eq_zero_iff _ (kernel R T e).injective

end SHIGURE.Ariadne.Conjugate
