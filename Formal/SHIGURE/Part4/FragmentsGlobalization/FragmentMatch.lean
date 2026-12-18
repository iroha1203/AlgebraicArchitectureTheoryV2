import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLimit

/-! # The matching category itself realizes the limit in (13.1) -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  (h : Filtered c)

/-- Use the strict inverse of the isomorphism in Theorem 3.5, equation (3.3). -/
def matched : Limits.Cone (diagram h) :=
  (cone h).extend c.ordinaryModelIso.inv

/-- The legs are the component projections of matching families. -/
theorem matched_at (i : c.Index) :
    (matched h).π.app (op i) = (OrdinaryMatch.project i).toCatHom := by
  change (c.ordinaryGlue ⋙ Selected.modelRestriction (c.subset i)).toCatHom = _
  rw [← c.ordinaryRead_project, ← CategoryTheory.Functor.assoc,
    c.ordinaryGlue_comp_read, CategoryTheory.Functor.id_comp]

/-- The strict overlap formulation is a limit for the ordered diagram. -/
def matchedLimit : Limits.IsLimit (matched h) :=
  (limit h).ofIsoLimit (Limits.Cones.extendIso (cone h) c.ordinaryModelIso.symm).symm

/-- Under these projections the canonical comparison really is ordinary reading. -/
theorem matched_hom :
    (comparison (matched h) (matchedLimit h)).hom = c.ordinaryRead.toCatHom := by
  apply (matchedLimit h).hom_ext
  intro i
  obtain ⟨j⟩ := i
  rw [comparison_at, matched_at]
  exact congrArg CategoryTheory.Functor.toCatHom (c.ordinaryRead_project j).symm

end SHIGURE.Fragments
