import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel
import Formal.SHIGURE.Part4.Ariadne.ReferenceTransport

/-! # Conjugation and kernel transport in Theorem 11.9

The two presentations may have different vertex and edge types.
The comparison uses only the square on the chosen reference paths.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n u' v'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  (R : Selection p q X) (T : Selection p q Y)

/-- Theorem 11.9. The endpoint isomorphisms carry equation (11.1)
across a commuting square of reference paths. Uniqueness on the
second path identifies the transported correction. -/
theorem transport (a : Quiver.Path x y) (b : Quiver.Path x' y')
    (e : X x ≅ Y x') (d : X y ≅ Y y')
    (h : R.path a ≫ d.hom = e.hom ≫ T.path b) (c : R.A x) :
    kernel R T d (R.rho a c) = T.rho b (kernel R T e c) := by
  apply T.rho_unique b (kernel R T e c)
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← h, Category.assoc, act R T d,
    ← Category.assoc, R.rho_spec, Category.assoc, h,
    ← Category.assoc e.hom, act R T e, Category.assoc]

/-- Theorem 11.9 for a pair of named edges. The square on their
reference operations gives the comparison for `Selection.edgeRho`. -/
theorem edge_transport (a : Edge V) (b : Edge W)
    (e : X a.1 ≅ Y b.1) (d : X a.2.1 ≅ Y b.2.1)
    (h : R.base a ≫ d.hom = e.hom ≫ T.base b) (c : R.A a.1) :
    kernel R T d (R.edgeRho a c) = T.edgeRho b (kernel R T e c) := by
  refine transport R T a.2.2.toPath b.2.2.toPath e d ?_ c
  rw [R.path_edge, T.path_edge]
  exact h

end SHIGURE.Ariadne.Conjugate
