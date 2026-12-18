import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRules

/-! # Object and arrow tests in the general limit of Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]

open Solutions
variable [IsFiltered c.Index] (h : Inclusions c)
  (T : Tests P) (R : Rules.{u,v} P)

omit [Category.{z} c.Index] [IsFiltered c.Index] in
/-- All checks are preserved and reflected for arbitrary diagrams of
native objects and morphisms, including the functor given by a limit lift. -/
theorem valid_iff (hv : R.visible c) {L : Cat.{u,u+1}} (F : L ⥤ Native U) :
    satisfies T R F ↔
      ∀ i, satisfies T R (F ⋙ Selected.modelRestriction (c.subset i)) := by
  constructor
  · intro a i
    exact ⟨fun x =>
      ⟨(fixed_iff T c (F.obj x)).mp (a.1 x).1 i,
        (R.accepts_iff hv (F.obj x)).mp (a.1 x).2 i⟩,
      fun _ _ f =>
      ⟨(fixedMap_iff T c (F.map f)).mp (a.2 f).1 i,
        (R.allows_iff hv (F.map f)).mp (a.2 f).2 i⟩⟩
  · intro a
    exact ⟨fun x =>
      ⟨(fixed_iff T c (F.obj x)).mpr (fun i => ((a i).1 x).1),
        (R.accepts_iff hv (F.obj x)).mpr (fun i => ((a i).1 x).2)⟩,
      fun _ _ f =>
      ⟨(fixedMap_iff T c (F.map f)).mpr (fun i => ((a i).2 f).1),
        (R.allows_iff hv (F.map f)).mpr (fun i => ((a i).2 f).2)⟩⟩

/-- Apply the same criterion to any cone, including a chosen limit cone. -/
theorem lift_valid (hv : R.visible c) (s : Limits.Cone (models h)) :
    satisfies T R ((universal h).lift s).toFunctor ↔
      ∀ i, satisfies T R (s.π.app (op i)).toFunctor := by
  rw [valid_iff T R hv]
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun k => satisfies T R (Cat.Hom.toFunctor k))
    ((universal h).fac s (op i)))

end SHIGURE.Fragments.General
