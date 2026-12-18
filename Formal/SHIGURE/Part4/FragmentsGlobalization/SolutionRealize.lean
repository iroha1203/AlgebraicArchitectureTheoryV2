import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionNative

/-! # Recovery of the entire primitive solution in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite Fragments
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} {S : c.Indexᵒᵖ ⥤ Type t} {L : Cat.{u,u+1}}
  (d : Readings h S L) (x : S.sections)

/-- The diagram over the original problem. -/
def Readings.global : L ⥤ Native U := recover (d.cone x)

/-- Every local solution is read back in its native category. -/
theorem Readings.global_at (i : c.Index) :
    d.global x ⋙ Selected.modelRestriction (c.subset i) = d.read i (x.val (op i)) :=
  (recover_at (d.cone x) i).trans (d.leg_eq x i)

/-- Strict agreement determines a unique global interpretation,
including the images of all arrows. -/
theorem Readings.only (F : L ⥤ Native U)
    (e : ∀ i, F ⋙ Selected.modelRestriction (c.subset i) = d.read i (x.val (op i))) :
    F = d.global x :=
  Fragments.unique (d.cone x) F (fun i => (e i).trans (d.leg_eq x i).symm)

/-- Induced order on the index category of local solution sets. -/
theorem cofiltered (h : Filtered c) : IsCofiltered c.Indexᵒᵖ := by
  haveI : Nonempty c.Index := h.inhabited
  haveI : IsDirectedOrder c.Index := ⟨h.later⟩
  infer_instance

/-- Finite nonempty sets of local solutions give an actual diagram
realizing some compatible section of those same solution sets. -/
theorem Readings.realization [∀ i, Nonempty (S.obj i)] [∀ i, Finite (S.obj i)] :
    ∃ a : S.sections, ∃! F : L ⥤ Native U, ∀ i,
      F ⋙ Selected.modelRestriction (c.subset i) = d.read i (a.val (op i)) := by
  haveI := cofiltered h
  obtain ⟨a⟩ := (compatible S).to_subtype
  exact ⟨a,d.global a,d.global_at a,d.only a⟩

end SHIGURE.Solutions
