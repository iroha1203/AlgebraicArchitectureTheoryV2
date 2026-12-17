import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel

/-! # Inverse and successive changes of objects in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  (R : Selection p q X) (T : Selection p q Y)

/-- Inverting the object isomorphism inverts the comparison of
vertical automorphisms, before any additive structure is used. -/
theorem vertical_symm {A B' : E} (e : A ≅ B') (a : Vertical p B') :
    vertical p e.symm a = (vertical p e).symm a := rfl

/-- Conjugating twice amounts to using the composite isomorphism. -/
theorem vertical_comp {A B' C : E} (e : A ≅ B') (d : B' ≅ C) (a : Vertical p A) :
    vertical p d (vertical p e a) = vertical p (e ≪≫ d) a := by
  apply arrow_injective
  simp only [arrow_vertical, Iso.trans_inv, Iso.trans_hom, Category.assoc]

/-- The inverse on actual kernel coordinates is given by the inverse
object isomorphism. -/
theorem kernel_symm (e : X x ≅ Y x') (a : T.A x') :
    kernel T R e.symm a = (kernel R T e).symm a := rfl

/-- Repeated comparisons of the additive corrections retain the
entire composite change of object. -/
theorem kernel_comp {U : Type r} [Quiver.{s} U] {Z : U → E} (M : Selection p q Z)
    {z : U} (e : X x ≅ Y x') (d : Y x' ≅ Z z) (a : R.A x) :
    kernel T M d (kernel R T e a) = kernel R M (e ≪≫ d) a :=
  congrArg (fun b => (M.coordinates z).symm (Additive.ofMul b))
    (vertical_comp e d (R.vertical a))

end SHIGURE.Ariadne.Conjugate
