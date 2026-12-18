import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFixed

/-! # The comparison functor preserves and reflects both tests in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

variable (T : Tests P) (R : Rules.{u,v} P) (p : Limits.IsLimit s)

/-- Equation (13.1) followed by a component, in the functor language. -/
theorem read_leg (i : c.Index) :
    (comparison s p).hom.toFunctor ⋙ leg s i = Selected.modelRestriction (c.subset i) :=
  congrArg Cat.Hom.toFunctor (comparison_at s p i)

/-- Simultaneous preservation and reflection on every interpretation. -/
theorem comparison_fixed (hv : R.visible c) (A : Native U) :
    fixed T A ∧ R.accepts A ↔
      ∀ i, fixed T ((leg s i).obj ((comparison s p).hom.toFunctor.obj A)) ∧
        R.accepts ((leg s i).obj ((comparison s p).hom.toFunctor.obj A)) := by
  rw [fixed_iff T c,R.accepts_iff hv,← forall_and]
  apply forall_congr'
  intro i
  rw [← read_leg s p i]
  rfl

/-- The fixed components and local constraints hold for precisely
the arrows whose images under (13.1) pass every stage test. -/
theorem comparison_allowed (hv : R.visible c) {A B : Native U} (f : A ⟶ B) :
    fixedMap T f ∧ R.allows f ↔
      ∀ i, fixedMap T ((leg s i).map ((comparison s p).hom.toFunctor.map f)) ∧
        R.allows ((leg s i).map ((comparison s p).hom.toFunctor.map f)) := by
  rw [fixedMap_iff T c,R.allows_iff hv,← forall_and]
  apply forall_congr'
  intro i
  rw [← read_leg s p i]
  rfl

end SHIGURE.Fragments
