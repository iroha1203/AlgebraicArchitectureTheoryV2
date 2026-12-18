import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralReading

/-! # Theorem 13.3 for all transitions of local solutions -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]
open Solutions
variable [IsFiltered c.Index] {h : Inclusions c} {S : c.Indexᵒᵖ ⥤ Type t}
  {L : Cat.{u,u+1}} (d : Reading h S L) (x : S.sections)

/-- Restore native models and maps from the original solution section. -/
def Reading.global : L ⥤ Native U :=
  ((universal h).lift (d.cone x)).toFunctor

/-- The comparison reads back each local diagram. -/
theorem Reading.global_at (i : c.Index) :
    d.global x ⋙ Selected.modelRestriction (c.subset i) = d.read i (x.val (op i)) :=
  congrArg Cat.Hom.toFunctor ((universal h).fac (d.cone x) (op i))

/-- Uniqueness for each given section includes the action on arrows. -/
theorem Reading.only (F : L ⥤ Native U)
    (e : ∀ i, F ⋙ Selected.modelRestriction (c.subset i) = d.read i (x.val (op i))) :
    F = d.global x :=
  congrArg Cat.Hom.toFunctor ((universal h).uniq (d.cone x) F.toCatHom
    (fun i => congrArg Functor.toCatHom (e i.unop)))

/-- Choose a section before reducing the model cones to the inclusion order. -/
theorem Reading.exists_solution [∀ i, Nonempty (S.obj i)] [∀ i, Finite (S.obj i)]
    (T : Tests P) (R : Rules.{u,v} P) (hv : R.visible c)
    (localTest : ∀ i y, satisfies T R (d.read i y)) :
    ∃ a : S.sections, ∃! F : L ⥤ Native U, satisfies T R F ∧
      ∀ i, F ⋙ Selected.modelRestriction (c.subset i) = d.read i (a.val (op i)) := by
  obtain ⟨a⟩ := (compatible S).to_subtype
  refine ⟨a,d.global a,⟨?_,d.global_at a⟩,fun F e => d.only a F e.2⟩
  exact (lift_valid h T R hv (d.cone a)).mpr (fun i => localTest i _)

end SHIGURE.Fragments.General
